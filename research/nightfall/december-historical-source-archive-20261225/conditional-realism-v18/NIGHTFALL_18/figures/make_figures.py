#!/usr/bin/env python3
"""Figures of Conditional Realism. orders.pdf is computed from unit-normal advances in flat spacetime;
spacetime.pdf uses ../verify/spacetime_data.json written by `spacetime.py --data`; region.pdf is the formula of Theorem 15.2(c);
information.pdf uses ../verify/information_data.json written by information.py."""
import json, os, numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({'font.family': 'serif', 'font.serif': ['DejaVu Serif'], 'mathtext.fontset': 'cm', 'font.size': 9, 'axes.edgecolor': '#666666', 'axes.linewidth': .7, 'xtick.color': '#666666', 'ytick.color': '#666666', 'pdf.fonttype': 42})
INK, MUTE, C1, C2, C3 = '#191919', '#666666', '#257de0', '#f47230', '#00b894'

# ---- events, instants, and the test of the theorem on spacetime ----
fig, (al, ar) = plt.subplots(1, 2, figsize=(6.3, 3.55), gridspec_kw=dict(width_ratios=[1, 1.22], wspace=1.02))
u = np.linspace(-1, 1, 201); obs = np.linspace(-.8, .8, 5)
for q in obs: al.plot([q, q], [-1, 1], color='#d4d4d4', lw=.9, zorder=1)
for sl, ls in ((.55, '-'), (0, '-'), (-.5, '-')):
    c_ = lambda v: sl*v + .13*sl*np.sin(3*v) + .10*v*v*(1 if sl == 0 else -.6*np.sign(sl)); al.plot(u, c_(u), color=C1, lw=1.7, ls=ls, zorder=2); w = np.linspace(-.22, .22, 20); al.plot(w, c_(w), color=INK, lw=2.6, solid_capstyle='butt', zorder=3)
al.plot(0, 0, 'o', color=INK, ms=6.5, mec='white', mew=1.2, zorder=4)
al.annotate('event: this observer,\nthis reading', xy=(-.02, -.05), xytext=(-1.0, -.84), fontsize=8, color=INK, va='center', bbox=dict(fc='white', ec='none', pad=1.5), arrowprops=dict(arrowstyle='-', color=MUTE, lw=.7, shrinkB=5, relpos=(.55, 1)))
al.text(-1.0, .82, 'three instants, three\nrecorded lengths', fontsize=8, color=INK, va='center', bbox=dict(fc='white', ec='none', pad=1.5))
al.set_xlim(-1.18, 1.12); al.set_ylim(-1.12, 1.12); al.set_xlabel('observer', color=INK); al.set_ylabel('reading', color=INK); al.set_xticks([]); al.set_yticks([])
for sd in ('top', 'right'): al.spines[sd].set_visible(False)
D = json.load(open(os.path.join(here, '..', 'verify', 'spacetime_data.json'))); nm = {'stiff fluid (massless scalar)': 'scalar field', 'clocks with Newtonian kinetic energy': "Newton's kinetic energy", 'clocks whose energy ignores motion': 'energy ignores motion', 'clocks with another limiting speed than the fields': 'clocks with own speed', "a massless vector without Gauss's law": "light without Gauss's law"}
lab = lambda r: ('dust, with light' if r[0] == 'light' else nm.get(r[0], r[0]) + r', $c^2=%g$' % r[1]) if r[2] else nm.get(r[0], r[0][2:] if r[0].startswith('a ') else r[0])
rows = [r for r in D if r[2]] + [None] + sorted([r for r in D if not r[2]], key=lambda r: -r[3]); ys = -np.arange(len(rows)); tk = []
for y_, r in zip(ys, rows):
    if r is None: continue
    tk.append((y_, lab(r))); ar.plot([r[4]], [y_], '|', color=MUTE, ms=7, mew=1.3, zorder=3); ar.plot([r[3]], [y_], 'o' if r[2] else 'D', color=C1 if r[2] else C2, ms=5.6 if r[2] else 5, mec='white', mew=.7, zorder=4)
ar.set_xscale('log'); ar.set_xlim(1e-8, .2); ar.set_ylim(-len(rows) + .4, .7); ar.set_yticks([t[0] for t in tk]); ar.set_yticklabels([t[1] for t in tk], fontsize=7.6, color=INK); ar.tick_params(axis='y', length=0); ar.set_xticks([1e-8, 1e-6, 1e-4, 1e-2]); ar.tick_params(axis='x', labelsize=8); ar.minorticks_off()
ar.grid(axis='x', color='#e6e6e6', lw=.6); ar.set_axisbelow(True); ar.set_xlabel('disagreement between instants', color=INK)
for sd in ('top', 'right', 'left'): ar.spines[sd].set_visible(False)
hd = [plt.Line2D([], [], color=MUTE, marker='|', ls='', ms=7, mew=1.3), plt.Line2D([], [], color=C1, marker='o', ls='', ms=5.6, mec='white'), plt.Line2D([], [], color=C2, marker='D', ls='', ms=5, mec='white')]
fig.legend(hd, ['recorded lengths', 'metric of events, closure holds', 'metric of events, closure violated'], loc='upper right', bbox_to_anchor=(.995, 1.0), ncol=3, frameon=False, fontsize=7.8, handletextpad=.25, columnspacing=1.2)
fig.subplots_adjust(left=.045, right=.985, top=.90, bottom=.125); fig.savefig(os.path.join(here, 'spacetime.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'spacetime.png'), dpi=170); plt.close(fig)

# ---- two orders of advancing clocks ----
x = np.linspace(-2.4, 2.4, 1201); bump = lambda c, w, a: (lambda y: a*np.exp(-((y - c)/w)**2)); A, B = bump(-.5, .85, .36), bump(.5, .85, .36)
def advance(X, T, n):
    dX, dT = np.gradient(X), np.gradient(T); r = np.sqrt(dX**2 - dT**2); return X + n*dT/r, T + n*dX/r
Xa, Ta = advance(x, 0*x, A(x)); Xab, Tab = advance(Xa, Ta, B(x)); Xb, Tb = advance(x, 0*x, B(x)); Xba, Tba = advance(Xb, Tb, A(x))
fig, ax = plt.subplots(figsize=(6.1, 2.75)); ax.plot(x, 0*x, color=MUTE, lw=1.2); ax.plot(Xa, Ta, color=C1, lw=1.1, ls=(0, (4, 3))); ax.plot(Xb, Tb, color=C2, lw=1.1, ls=(0, (4, 3)))
ax.plot(Xab, Tab, color=INK, lw=1.6)
for x0 in np.linspace(-1.2, 1.2, 7):
    i = np.argmin(abs(x - x0)); ax.plot([x[i], Xa[i], Xab[i]], [0, Ta[i], Tab[i]], color=C1, lw=.9, alpha=.8); ax.plot([x[i], Xb[i], Xba[i]], [0, Tb[i], Tba[i]], color=C2, lw=.9, alpha=.8)
    ax.plot(x[i], 0, 'o', color=INK, ms=3.5); ax.plot(Xab[i], Tab[i], 'o', color=C1, ms=6, mec='white', mew=.8); ax.plot(Xba[i], Tba[i], 'D', color=C2, ms=5, mec='white', mew=.8)
ax.text(2.45, 0, 'first instant', va='center', fontsize=8.5, color=INK)
ax.annotate('second instant,\nthe same for both orders', xy=(1.3, float(np.interp(1.3, Xab, Tab))), xytext=(1.95, .47), fontsize=8.5, color=INK, va='center', arrowprops=dict(arrowstyle='-', color=MUTE, lw=.7))
ax.plot([-2.42], [.62], 'o', color=C1, ms=6, mec='white'); ax.text(-2.3, .62, 'left clocks advance first', fontsize=8.5, va='center', color=INK); ax.plot([-2.42], [.53], 'D', color=C2, ms=5, mec='white'); ax.text(-2.3, .53, 'right clocks advance first', fontsize=8.5, va='center', color=INK)
ax.set_xlim(-2.55, 3.55); ax.set_ylim(-.06, .68); ax.axis('off'); fig.tight_layout(pad=.2); fig.savefig(os.path.join(here, 'orders.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'orders.png'), dpi=170); plt.close(fig)

# ---- region of classical visibilities for a common phase ----
fig, ax = plt.subplots(figsize=(3.75, 3.6)); v = np.linspace(0, 1, 801); ramp = ['#8dbbf0', '#4f97e6', '#1f69c1', '#0c3566']
for (th, lb), col in zip(((.1, r'$\theta=0.1$'), (.5, r'$\theta=0.5$'), (1., r'$\theta=1$'), (np.pi, r'$\theta=\pi$')), ramp):
    q = np.sin(th/2)**2; w = (1 - v)/(1 - v + v*q); ax.plot(v, w, color=col, lw=1.8, zorder=2); d = 1/(1 + np.sin(th/2)); ax.text(d - .012, d - .012, lb, color=INK, fontsize=8.5, ha='right', va='top', bbox=dict(fc='white', ec='none', pad=.8), zorder=3)
ax.plot(1, 1, 'o', color=C2, ms=7, mec='white', mew=1, clip_on=False, zorder=4); ax.annotate('gravity without waves', xy=(1, 1), xytext=(.30, 1.075), fontsize=8.5, color=INK, va='center', annotation_clip=False, arrowprops=dict(arrowstyle='-', color=MUTE, lw=.7, shrinkB=5))
ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.set_aspect('equal'); ax.set_xticks([0, .5, 1]); ax.set_yticks([0, .5, 1]); ax.set_xlabel('visibility of system 1', color=INK); ax.set_ylabel('visibility of system 2', color=INK); ax.grid(color='#e6e6e6', lw=.6); ax.set_axisbelow(True)
for sd in ('top', 'right'): ax.spines[sd].set_visible(False)
fig.subplots_adjust(left=.16, right=.93, top=.90, bottom=.14); fig.savefig(os.path.join(here, 'region.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'region.png'), dpi=190); plt.close(fig)

# ---- metric function of a gravitational pulse from relative entropies ----
D = json.load(open(os.path.join(here, '..', 'verify', 'information_data.json')))
nu = lambda T, R: (lambda q: (1 - 2*R*R*((1 + R*R - T*T)**2 - 4*T*T)/q**2 + (R*R - T*T - 1)/np.sqrt(q))/2)((1 + R*R - T*T)**2 + 4*T*T)
fig, ax = plt.subplots(figsize=(6.1, 3.0)); R = np.linspace(0, 3.5, 700)
for T, col, mk, lab in (('0', C1, 'o', r'$T=0$'), ('1', C2, 's', r'$T=a$'), ('2', C3, '^', r'$T=2a$')):
    ax.plot(R, nu(float(T), R), color=col, lw=1.8); p = np.array(D[T]); ax.plot(p[:, 0], p[:, 1], mk, color=col, ms=5.2, mec='white', mew=.7)
ax.text(1.17, .265, r'$T=0$', color=INK, fontsize=9.5); ax.text(.5, .245, r'$T=a$', color=INK, ha='right', fontsize=9.5); ax.text(1.62, .245, r'$T=2a$', color=INK, fontsize=9.5)
ax.plot([], [], color=MUTE, lw=1.8, label='exact solution'); ax.plot([], [], 'o', color=MUTE, ms=5.2, mec='white', label='from relative entropies of the chain'); ax.legend(frameon=False, loc='lower right', fontsize=8.5, handlelength=1.6)
ax.set_xlim(0, 3.5); ax.set_ylim(0, 1); ax.set_xlabel(r'radius $R/a$', color=INK); ax.set_ylabel(r'metric function $\nu/\nu_\infty$', color=INK); ax.grid(axis='y', color='#e6e6e6', lw=.6); ax.set_axisbelow(True)
for s in ('top', 'right'): ax.spines[s].set_visible(False)
fig.tight_layout(pad=.4); fig.savefig(os.path.join(here, 'information.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'information.png'), dpi=170)
print('two orders: largest separation of the two final surfaces %.3f, largest displacement of an observer %.3f' % (np.abs(np.interp(Xab, Xba, Tba) - Tab).max(), np.abs(Xab - Xba).max()))
