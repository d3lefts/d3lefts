import PoweredDensity
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement

namespace Nightfall.PoweredClosure

/-- The image of n-th powering on the q-torsion group is exactly the
    image of gcd(n,q)-th powering. No cyclicity hypothesis is needed. -/
theorem torsion_power_image_gcd {G : Type*} [Group G] (q n : ℕ) (b : G) :
    (∃ x : G, x ^ q = 1 ∧ x ^ n = b) ↔
      ∃ x : G, x ^ q = 1 ∧ x ^ (n.gcd q) = b := by
  constructor
  · rintro ⟨x,hq,hn⟩
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_left n q
    refine ⟨x ^ k, ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hq, one_pow]
    · rw [← pow_mul, Nat.mul_comm, ← hk, hn]
  · rintro ⟨x,hq,hg⟩
    have hqi : x ^ (q : ℤ) = 1 := by simpa using hq
    refine ⟨x ^ Nat.gcdA n q, ?_, ?_⟩
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hqi, one_zpow]
    · calc
        (x ^ Nat.gcdA n q) ^ n =
            x ^ ((n : ℤ) * Nat.gcdA n q + (q : ℤ) * Nat.gcdB n q) := by
          rw [zpow_add, zpow_mul x (q : ℤ), hqi, one_zpow, mul_one]
          calc
            (x ^ Nat.gcdA n q) ^ n = x ^ (Nat.gcdA n q * (n : ℤ)) := by
              rw [zpow_mul, zpow_natCast]
            _ = _ := by rw [mul_comm]
        _ = b := by rw [← Nat.gcd_eq_gcd_ab, zpow_natCast, hg]

variable {K J I D L : Type*} [Field K] [Fintype D] [DecidableEq D]

def admissible (q n : ℕ) (b : I → Kˣ) : Prop :=
  ∀ i, ∃ u : Kˣ, u ^ q = 1 ∧ u ^ n = b i

theorem admissible_gcd (q n : ℕ) (b : I → Kˣ) :
    admissible q n b ↔ admissible q (n.gcd q) b := by
  simp only [admissible, torsion_power_image_gcd q n]

/-- No extra restriction is introduced by looking for fixed-coordinate
    roots in the q-torsion group, provided q kills all torsion. -/
theorem admissible_iff_has_root (q n : ℕ) (hn : 0 < n) (b : I → Kˣ)
    (hb : ∀ i, IsOfFinOrder (b i)) (hq : ∀ x : Kˣ, IsOfFinOrder x → x ^ q = 1) :
    admissible q n b ↔ ∃ x : I → Kˣ, ∀ i, x i ^ n = b i := by
  constructor
  · intro h
    choose x _ hx using h
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩ i
    have hfin : IsOfFinOrder (x i) :=
      (isOfFinOrder_pow.mp (by rw [hx i]; exact hb i)).resolve_right hn.ne'
    exact ⟨x i,hq _ hfin,hx i⟩

/-- For a torsion target, the exact solutions of a fixed diagonal
    coordinate equation repeat modulo the common torsion exponent. -/
theorem fixed_root_periodic {G : Type*} [Group G] (q n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hr : n % q = m % q) (b x : G) (hb : IsOfFinOrder b)
    (hq : ∀ y : G, IsOfFinOrder y → y ^ q = 1) :
    x ^ n = b ↔ x ^ m = b := by
  have hreduce (k : ℕ) (ht : x ^ q = 1) : x ^ k = x ^ (k % q) := by
    conv_lhs => rw [← Nat.mod_add_div k q]
    rw [pow_add, pow_mul, ht, one_pow, mul_one]
  constructor
  · intro h
    have hf : IsOfFinOrder x :=
      (isOfFinOrder_pow.mp (by rw [h]; exact hb)).resolve_right hn
    calc
      x ^ m = x ^ (m % q) := hreduce m (hq x hf)
      _ = x ^ (n % q) := by rw [hr]
      _ = b := (hreduce n (hq x hf)).symm.trans h
  · intro h
    have hf : IsOfFinOrder x :=
      (isOfFinOrder_pow.mp (by rw [h]; exact hb)).resolve_right hm
    calc
      x ^ n = x ^ (n % q) := hreduce n (hq x hf)
      _ = x ^ (m % q) := by rw [hr]
      _ = b := (hreduce m (hq x hf)).symm.trans h

/-- Images in ambient affine space after integer diagonalization:
    fixed coordinates must have an n-th root, and free coordinates are n-th powers.
    The label's parametrization already contains its fixed coordinates. -/
def poweredPieces (a : L → J → K) (E : L → J → D → ℤ)
    (b : L → I → Kˣ) (q n : ℕ) : Set (J → K) :=
  {z | ∃ l : L, admissible q n (b l) ∧
    ∃ x : D → Kˣ, param (a l) (E l) (fun i => x i ^ n) = z}

def eligiblePieces (a : L → J → K) (E : L → J → D → ℤ)
    (b : L → I → Kˣ) (q n : ℕ) : Set (J → K) :=
  {z | ∃ l : L, admissible q n (b l) ∧ ∃ x : D → Kˣ, param (a l) (E l) x = z}

/-- This endpoint uses exact K-points on the left. It does not assert that
    the set of powered free parameters equals the full torus. -/
theorem affineClosure_poweredPieces [CharZero K] (a : L → J → K)
    (E : L → J → D → ℤ) (b : L → I → Kˣ) (q n : ℕ) (hn : n ≠ 0) :
    affineClosure (poweredPieces a E b q n) =
      affineClosure (eligiblePieces a E b q (n.gcd q)) := by
  classical
  ext z
  constructor
  · intro hz P hP
    apply hz P
    rintro _ ⟨l,hl,x,rfl⟩
    exact hP _ ⟨l, (admissible_gcd q n (b l)).mp hl, (fun i => x i ^ n), rfl⟩
  · intro hz P hP
    apply hz P
    rintro _ ⟨l,hl,x,rfl⟩
    have hm : param (a l) (E l) x ∈ affineClosure (Set.range (param (a l) (E l))) :=
      fun Q hQ => hQ _ ⟨x,rfl⟩
    rw [← powered_param_affineClosure (a l) (E l) n hn] at hm
    exact hm P (by
      rintro _ ⟨y,rfl⟩
      exact hP _ ⟨l,(admissible_gcd q n (b l)).mpr hl,y,rfl⟩)

theorem poweredPieces_closure_gcd_invariant [CharZero K]
    (a : L → J → K) (E : L → J → D → ℤ) (b : L → I → Kˣ)
    (q n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) (h : n.gcd q = m.gcd q) :
    affineClosure (poweredPieces a E b q n) =
      affineClosure (poweredPieces a E b q m) := by
  rw [affineClosure_poweredPieces _ _ _ _ _ hn,
    affineClosure_poweredPieces _ _ _ _ _ hm, h]

/-- Exact powered points in diagonal coordinates, with the fixed-coordinate
    equations stated on the original inputs, not as a prefiltered label test. -/
def poweredNormalImage (a : L → J → K) (E : L → J → D → ℤ)
    (b : L → I → Kˣ) (n : ℕ) : Set (J → K) :=
  {z | ∃ l : L, ∃ v : I → Kˣ, ∃ x : D → Kˣ,
    (∀ i, v i ^ n = b l i) ∧ param (a l) (E l) (fun i => x i ^ n) = z}

theorem poweredNormalImage_eq (a : L → J → K) (E : L → J → D → ℤ)
    (b : L → I → Kˣ) (q n : ℕ) (hn : 0 < n) (hb : ∀ l i, IsOfFinOrder (b l i))
    (hq : ∀ x : Kˣ, IsOfFinOrder x → x ^ q = 1) :
    poweredNormalImage a E b n = poweredPieces a E b q n := by
  ext z
  constructor
  · rintro ⟨l,v,x,hv,hx⟩
    exact ⟨l,(admissible_iff_has_root q n hn (b l) (hb l) hq).mpr ⟨v,hv⟩,x,hx⟩
  · rintro ⟨l,ha,x,hx⟩
    obtain ⟨v,hv⟩ := (admissible_iff_has_root q n hn (b l) (hb l) hq).mp ha
    exact ⟨l,v,x,hv,hx⟩

theorem poweredNormalImage_closure [CharZero K] (a : L → J → K) (E : L → J → D → ℤ)
    (b : L → I → Kˣ) (q n : ℕ) (hn : 0 < n) (hb : ∀ l i, IsOfFinOrder (b l i))
    (hq : ∀ x : Kˣ, IsOfFinOrder x → x ^ q = 1) :
    affineClosure (poweredNormalImage a E b n) =
      affineClosure (eligiblePieces a E b q (n.gcd q)) := by
  rw [poweredNormalImage_eq a E b q n hn hb hq,
    affineClosure_poweredPieces a E b q n hn.ne']

/-- Pulling the normal-form input conditions back through any decoding map
    preserves the exact modulo-q equality. The off-diagonal counterpart is
    obtained by intersecting both sides with the same inequality. -/
theorem normalInputs_periodic {X : Type*}
    (decode : L → (I → Kˣ) → (D → Kˣ) → X) (b : L → I → Kˣ)
    (q n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) (hr : n % q = m % q)
    (hb : ∀ l i, IsOfFinOrder (b l i)) (hq : ∀ x : Kˣ, IsOfFinOrder x → x ^ q = 1) :
    {z | ∃ l : L, ∃ v : I → Kˣ, ∃ x : D → Kˣ,
      (∀ i, v i ^ n = b l i) ∧ decode l v x = z} =
    {z | ∃ l : L, ∃ v : I → Kˣ, ∃ x : D → Kˣ,
      (∀ i, v i ^ m = b l i) ∧ decode l v x = z} := by
  ext z
  constructor
  · rintro ⟨l,v,x,hv,hx⟩
    exact ⟨l,v,x,fun i => (fixed_root_periodic q n m hn hm hr (b l i) (v i) (hb l i) hq).mp (hv i),hx⟩
  · rintro ⟨l,v,x,hv,hx⟩
    exact ⟨l,v,x,fun i => (fixed_root_periodic q n m hn hm hr (b l i) (v i) (hb l i) hq).mpr (hv i),hx⟩

#print axioms torsion_power_image_gcd
#print axioms admissible_iff_has_root
#print axioms fixed_root_periodic
#print axioms affineClosure_poweredPieces
#print axioms poweredPieces_closure_gcd_invariant
#print axioms poweredNormalImage_eq
#print axioms poweredNormalImage_closure
#print axioms normalInputs_periodic
end Nightfall.PoweredClosure
