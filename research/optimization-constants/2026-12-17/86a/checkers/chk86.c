/* chk86: independent checker (C, FLINT/Arb ball arithmetic) for C86 upper-bound certificates.
 * Input is written by prep.py (which checks the exact conditions). This program checks, rigorously:
 *   (3) int log|Q_j| dmu > 0 for every weighted auxiliary Q_j;
 *   (4) f(x) = U(x) - sum_j b_j log|Q_j(x)| > 0 on every support cell (endpoints included).
 * U(x) = sum_k J_k G(x - e_k), G(t) = t^2 (log|t|/2 - 3/4), G' = t (log|t| - 1), G'' = log|t|  (J_k = slope jumps).
 * On I = [c - r, c + r], every term is put in one of three groups:
 *   far knot / far root (certified distance > 2r): exact value and derivative at c; second derivative enclosed on I;
 *   near knot (|c - e_k| + r < 1): value and derivative at c, remainder G(t+h)-G(t)-hG'(t) in [r^2(log(r/2)-1), 0];
 *   near root: -b log|x - a| >= -b log(|c - a| + r) on I.
 * f(c+h) >= f0 - |f1| r + (r^2/2) min(0, inf f''_far(I)) + near remainders.  Intervals are bisected until > 0.
 * usage: chk86 input.txt [prec] [maxdepth]                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpq.h>
#include <flint/fmpz_poly.h>
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/arb_fmpz_poly.h>
#include <omp.h>

static slong PREC = 192;
static int MAXDEPTH = 30;
static long nk, np, ncell;
static fmpq *eq;            /* knots, exact */
static arb_ptr ea, Ja;      /* knots and jumps as balls */
static fmpq_t mass;
typedef struct { long deg; fmpz_poly_t P; arb_t b; acb_ptr roots; int *isreal; } aux_t;
static aux_t *aux;
static arb_t logc;          /* sum_j b_j log lc_j */
static fmpq *clo, *chi;

static void rd_fmpz(FILE *f, fmpz_t z) { char buf[100000]; if (fscanf(f, "%99999s", buf) != 1) { fprintf(stderr, "read error\n"); exit(2); } fmpz_set_str(z, buf, 10); }
static void rd_fmpq(FILE *f, fmpq_t q) { fmpz_t a, b; fmpz_init(a); fmpz_init(b); rd_fmpz(f, a); rd_fmpz(f, b); fmpq_set_fmpz_frac(q, a, b); fmpz_clear(a); fmpz_clear(b); }

/* G(t) and G'(t) for a real ball t that does not contain 0 */
static void Gr(arb_t res, const arb_t t, slong prec) {
    arb_t a, l; arb_init(a); arb_init(l);
    arb_abs(a, t); arb_log(l, a, prec); arb_mul_2exp_si(l, l, -1);
    arb_set_d(a, 0.75); arb_sub(l, l, a, prec);
    arb_sqr(a, t, prec); arb_mul(res, a, l, prec);
    arb_clear(a); arb_clear(l);
}
static void Gpr(arb_t res, const arb_t t, slong prec) {
    arb_t a; arb_init(a);
    arb_abs(a, t); arb_log(a, a, prec); arb_sub_ui(a, a, 1, prec); arb_mul(res, t, a, prec);
    arb_clear(a);
}
/* Re G(w) for complex w off the real axis (principal log) */
static void Gc(arb_t res, const acb_t w, slong prec) {
    acb_t l, q; acb_init(l); acb_init(q);
    acb_log(l, w, prec); acb_mul_2exp_si(l, l, -1);
    arb_t c; arb_init(c); arb_set_d(c, 0.75); arb_sub(acb_realref(l), acb_realref(l), c, prec); arb_clear(c);
    acb_sqr(q, w, prec); acb_mul(q, q, l, prec); arb_set(res, acb_realref(q));
    acb_clear(l); acb_clear(q);
}

/* certified lower bound of f on [lo, hi]; returns 1 if > 0, writes the lower bound (as double) */
static int interval_ok(const fmpq_t lo, const fmpq_t hi, double *lb) {
    slong prec = PREC;
    fmpq_t cq, rq; fmpq_init(cq); fmpq_init(rq);
    fmpq_add(cq, lo, hi); fmpq_div_2exp(cq, cq, 1);
    fmpq_sub(rq, hi, lo); fmpq_div_2exp(rq, rq, 1);
    arb_t c, r, r2, t, tI, v, f0, f1, S2, rem, nearlo, one, tmp;
    arb_init(c); arb_init(r); arb_init(r2); arb_init(t); arb_init(tI); arb_init(v); arb_init(f0); arb_init(f1);
    arb_init(S2); arb_init(rem); arb_init(nearlo); arb_init(one); arb_init(tmp);
    arb_set_fmpq(c, cq, prec); arb_set_fmpq(r, rq, prec); arb_sqr(r2, r, prec); arb_one(one);
    /* r^2 (log(r/2) - 1) */
    arb_mul_2exp_si(tmp, r, -1); arb_log(nearlo, tmp, prec); arb_sub_ui(nearlo, nearlo, 1, prec); arb_mul(nearlo, nearlo, r2, prec);
    int ok = 1;
    for (long k = 0; k < nk && ok; k++) {
        arb_sub(t, c, ea + k, prec);
        arb_abs(tmp, t);
        arb_mul_2exp_si(v, r, 1);
        if (arb_gt(tmp, v)) {                       /* far knot */
            Gr(v, t, prec); arb_addmul(f0, Ja + k, v, prec);
            Gpr(v, t, prec); arb_addmul(f1, Ja + k, v, prec);
            arb_set(tI, t); arb_add_error(tI, r);
            arb_abs(tI, tI); arb_log(v, tI, prec); arb_addmul(S2, Ja + k, v, prec);
        } else {                                    /* near knot */
            arb_add(v, tmp, r, prec);
            if (!arb_lt(v, one) || arb_contains_zero(t)) { ok = 0; break; }
            Gr(v, t, prec); arb_addmul(f0, Ja + k, v, prec);
            Gpr(v, t, prec); arb_addmul(f1, Ja + k, v, prec);
            if (arb_is_positive(Ja + k)) arb_addmul(rem, Ja + k, nearlo, prec);
        }
    }
    acb_t w, wI, z; acb_init(w); acb_init(wI); acb_init(z);
    for (long j = 0; j < np && ok; j++) {
        for (long i = 0; i < aux[j].deg; i++) {
            acb_set_arb(w, c); acb_sub(w, w, aux[j].roots + i, prec);
            acb_abs(v, w, prec);
            arb_mul_2exp_si(tmp, r, 1);
            if (arb_gt(v, tmp)) {                   /* far root */
                arb_log(tmp, v, prec); arb_submul(f0, aux[j].b, tmp, prec);
                acb_inv(z, w, prec); arb_submul(f1, aux[j].b, acb_realref(z), prec);
                acb_set(wI, w); arb_add_error(acb_realref(wI), r);
                acb_sqr(z, wI, prec); acb_inv(z, z, prec);
                if (!acb_is_finite(z)) { ok = 0; break; }
                arb_addmul(S2, aux[j].b, acb_realref(z), prec);
            } else {                                /* near root: -b log|x-a| >= -b log(|c-a| + r) */
                arb_add(tmp, v, r, prec); arb_log(tmp, tmp, prec);
                arb_submul(rem, aux[j].b, tmp, prec);
            }
        }
    }
    acb_clear(w); acb_clear(wI); acb_clear(z);
    if (ok) {
        arb_sub(f0, f0, logc, prec);
        /* (r^2/2) min(0, inf S2) */
        arb_get_lbound_arf(arb_midref(tmp), S2, prec); mag_zero(arb_radref(tmp));
        if (arb_is_negative(tmp)) { arb_mul(tmp, tmp, r2, prec); arb_mul_2exp_si(tmp, tmp, -1); arb_add(rem, rem, tmp, prec); }
        arb_abs(f1, f1); arb_mul(f1, f1, r, prec);
        arb_sub(v, f0, f1, prec); arb_add(v, v, rem, prec);
        if (!arb_is_finite(v)) ok = 0;
        else { arf_t lbd; arf_init(lbd); arb_get_lbound_arf(lbd, v, prec); *lb = arf_get_d(lbd, ARF_RND_FLOOR); ok = arf_sgn(lbd) > 0; arf_clear(lbd); }
    }
    arb_clear(c); arb_clear(r); arb_clear(r2); arb_clear(t); arb_clear(tI); arb_clear(v); arb_clear(f0); arb_clear(f1);
    arb_clear(S2); arb_clear(rem); arb_clear(nearlo); arb_clear(one); arb_clear(tmp);
    fmpq_clear(cq); fmpq_clear(rq);
    return ok;
}

static int check_cell(long ci, long *nint, double *worst) {
    long cap = 4 * MAXDEPTH + 8, top = 0;
    fmpq *slo = flint_malloc(cap * sizeof(fmpq)), *shi = flint_malloc(cap * sizeof(fmpq)); int *sd = flint_malloc(cap * sizeof(int));
    for (long i = 0; i < cap; i++) { fmpq_init(slo + i); fmpq_init(shi + i); }
    fmpq_set(slo, clo + ci); fmpq_set(shi, chi + ci); sd[0] = 0; top = 1;
    int ok = 1; *nint = 0; *worst = 1e300;
    fmpq_t mid; fmpq_init(mid);
    while (top > 0) {
        top--; (*nint)++;
        double lb;
        if (interval_ok(slo + top, shi + top, &lb)) { if (lb < *worst) *worst = lb; continue; }
        if (sd[top] >= MAXDEPTH) { ok = 0; break; }
        int d = sd[top] + 1;
        fmpq_add(mid, slo + top, shi + top); fmpq_div_2exp(mid, mid, 1);
        fmpq_set(slo + top + 1, mid); fmpq_set(shi + top + 1, shi + top); sd[top + 1] = d;
        fmpq_set(shi + top, mid); sd[top] = d;
        top += 2;
    }
    fmpq_clear(mid);
    for (long i = 0; i < cap; i++) { fmpq_clear(slo + i); fmpq_clear(shi + i); }
    flint_free(slo); flint_free(shi); flint_free(sd);
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: chk86 input.txt [prec] [maxdepth]\n"); return 2; }
    if (argc > 2) PREC = atol(argv[2]);
    if (argc > 3) MAXDEPTH = atoi(argv[3]);
    FILE *f = fopen(argv[1], "r");
    if (fscanf(f, "%ld", &nk) != 1) return 2;
    eq = flint_malloc(nk * sizeof(fmpq)); ea = _arb_vec_init(nk); Ja = _arb_vec_init(nk);
    fmpq_t q; fmpq_init(q);
    for (long k = 0; k < nk; k++) { fmpq_init(eq + k); rd_fmpq(f, eq + k); arb_set_fmpq(ea + k, eq + k, PREC); rd_fmpq(f, q); arb_set_fmpq(Ja + k, q, PREC); }
    fmpq_init(mass); rd_fmpq(f, mass);
    if (fscanf(f, "%ld", &np) != 1) return 2;
    aux = flint_malloc(np * sizeof(aux_t)); arb_init(logc);
    arb_t m; arb_init(m); arb_set_fmpq(m, mass, PREC);
    int allint = 1; double minint = 1e300; long minj = -1;
    for (long j = 0; j < np; j++) {
        if (fscanf(f, "%ld", &aux[j].deg) != 1) return 2;
        fmpz_poly_init(aux[j].P); fmpz_t co; fmpz_init(co);
        for (long i = 0; i <= aux[j].deg; i++) { rd_fmpz(f, co); fmpz_poly_set_coeff_fmpz(aux[j].P, i, co); }
        arb_init(aux[j].b); rd_fmpq(f, q); arb_set_fmpq(aux[j].b, q, PREC);
        aux[j].roots = _acb_vec_init(aux[j].deg);
        arb_fmpz_poly_complex_roots(aux[j].roots, aux[j].P, 0, PREC);
        /* log of leading coefficient */
        arb_t lc; arb_init(lc); fmpz_poly_get_coeff_fmpz(co, aux[j].P, aux[j].deg); arb_set_fmpz(lc, co); arb_log(lc, lc, PREC);
        arb_addmul(logc, aux[j].b, lc, PREC);
        /* integral: m log lc + sum over roots of Re sum_k J_k G(a - e_k) */
        arb_t I, g; arb_init(I); arb_init(g); arb_mul(I, m, lc, PREC);
        acb_t w; acb_init(w);
        int okj = 1;
        for (long i = 0; i < aux[j].deg; i++) {
            int real = acb_is_real(aux[j].roots + i);
            for (long k = 0; k < nk; k++) {
                acb_sub_arb(w, aux[j].roots + i, ea + k, PREC);
                if (real) { if (arb_contains_zero(acb_realref(w))) { okj = 0; break; } Gr(g, acb_realref(w), PREC); }
                else { if (arb_contains_zero(acb_imagref(w))) { okj = 0; break; } Gc(g, w, PREC); }
                arb_addmul(I, Ja + k, g, PREC);
            }
        }
        if (!okj || !arb_is_positive(I)) { allint = 0; printf("integral NOT certified positive for auxiliary %ld (degree %ld)\n", j, aux[j].deg); }
        double di = arf_get_d(arb_midref(I), ARF_RND_NEAR);
        if (di < minint) { minint = di; minj = j; }
        acb_clear(w); arb_clear(I); arb_clear(g); arb_clear(lc); fmpz_clear(co);
    }
    printf("integrals: %ld auxiliaries, %s; smallest %.10e (auxiliary %ld)\n", np, allint ? "all certified > 0" : "FAILED", minint, minj);
    fflush(stdout);
    if (fscanf(f, "%ld", &ncell) != 1) return 2;
    clo = flint_malloc(ncell * sizeof(fmpq)); chi = flint_malloc(ncell * sizeof(fmpq));
    for (long i = 0; i < ncell; i++) { fmpq_init(clo + i); fmpq_init(chi + i); rd_fmpq(f, clo + i); rd_fmpq(f, chi + i); }
    fclose(f);
    long tot = 0, bad = 0; double worst = 1e300; long worstcell = -1;
    long *badlist = calloc(ncell, sizeof(long));
    #pragma omp parallel for schedule(dynamic, 4) reduction(+:tot)
    for (long i = 0; i < ncell; i++) {
        long ni; double w;
        int ok = check_cell(i, &ni, &w);
        tot += ni;
        #pragma omp critical
        {
            if (!ok) badlist[bad++] = i;
            else if (w < worst) { worst = w; worstcell = i; }
        }

    }
    printf("positivity: %ld support cells, %ld intervals, %ld failed; smallest certified lower bound %.4e (cell %ld at %.10f)\n",
           ncell, tot, bad, worst, worstcell, worstcell >= 0 ? fmpq_get_d(clo + worstcell) : 0.0);
    for (long i = 0; i < bad && i < 20; i++) printf("  failed cell %ld: [%.12f, %.12f]\n", badlist[i], fmpq_get_d(clo + badlist[i]), fmpq_get_d(chi + badlist[i]));
    int valid = allint && bad == 0;
    printf("%s\n", valid ? "VALID" : "NOT CERTIFIED");
    return valid ? 0 : 1;
}
