import Nightfall.KernelCertificate
import Nightfall.SignedCatalogue
import Mathlib.Tactic

open scoped BigOperators
namespace Nightfall.Recoverability

variable {D I B J : Type*} [Fintype D] [DecidableEq D]

def supportExtend {K : Type*} [Zero K] (U : Finset (D ⊕ D)) (x : U → K)
    (d : D ⊕ D) : K := if h : d ∈ U then x ⟨d,h⟩ else 0

omit [Fintype D] in
theorem supportExtend_zero_iff {K : Type*} [Zero K]
    (U : Finset (D ⊕ D)) (x : U → K) (hx : ∀ i, x i ≠ 0) (d : D ⊕ D) :
    supportExtend U x d = 0 ↔ d ∉ U := by
  by_cases h : d ∈ U <;> simp [supportExtend,h,hx]

def candidateValue {U : Type*} (b : B → U → ℤ) (s : U → Bool) (o : Option B)
    (i : U) : ℚ := maskSign s i * (2:ℚ)^candidateDirection b o i

theorem candidateValue_ne_zero {U : Type*} (b : B → U → ℤ)
    (s : U → Bool) (o : Option B) (i : U) :
    candidateValue b s o i ≠ 0 := by
  apply mul_ne_zero
  · cases h : s i <;> simp [maskSign,h]
  · exact zpow_ne_zero _ (by norm_num)

omit [Fintype D] in
theorem finite_supported_direction_test [Fintype B]
    (U : Finset (D ⊕ D))
    (A : J → U → ℤ) (η : J → ℚ) (hη : ∀ j, η j=-1 ∨ η j=1)
    (b : B → U → ℤ) (hb : ∀ k, rowKernel A (b k))
    (hspan : ∀ v : U → ℚ, rowKernel A v → ∃ c : B → ℚ,
      ∀ i, v i=∑ k, c k*(b k i : ℚ)) :
    (∃ x : U → ℝ, (∀ i, x i ≠ 0) ∧ laurentRows A (fun j => (η j : ℝ)) x ∧
      ∃ d : D, supportExtend U x (Sum.inl d) ≠ supportExtend U x (Sum.inr d)) ↔
    (∃ s : U → Bool, ∃ o : Option B, laurentRows A η (candidateValue b s o) ∧
      ∃ d : D, supportExtend U (candidateValue b s o) (Sum.inl d) ≠
        supportExtend U (candidateValue b s o) (Sum.inr d)) := by
  classical
  constructor
  · rintro ⟨x,hx,hrows,d,hd⟩
    by_cases hp : Sum.inl d ∈ U
    · by_cases hq : Sum.inr d ∈ U
      · have hneq : x ⟨Sum.inl d,hp⟩ ≠ x ⟨Sum.inr d,hq⟩ := by
          simpa [supportExtend,hp,hq] using hd
        obtain ⟨s,o,hs,hne⟩ := (finite_laurent_direction_test A η hη b hb hspan
          ⟨Sum.inl d,hp⟩ ⟨Sum.inr d,hq⟩).mp ⟨x,hx,hrows,hneq⟩
        exact ⟨s,o,hs,d,by simpa [supportExtend,hp,hq,candidateValue] using hne⟩
      · obtain ⟨hs,_⟩ := laurent_sign_and_kernel A η x hx hη hrows
        let s : U → Bool := fun i => decide (x i < 0)
        have hs' : candidateValue b s none = fun i => realSign (x i) := by
          funext i
          by_cases h : x i < 0 <;> simp [candidateValue,candidateDirection,maskSign,s,realSign,h]
        refine ⟨s,none,by rw [hs']; exact hs,d,?_⟩
        simpa [supportExtend,hp,hq] using candidateValue_ne_zero b s none ⟨Sum.inl d,hp⟩
    · by_cases hq : Sum.inr d ∈ U
      · obtain ⟨hs,_⟩ := laurent_sign_and_kernel A η x hx hη hrows
        let s : U → Bool := fun i => decide (x i < 0)
        have hs' : candidateValue b s none = fun i => realSign (x i) := by
          funext i
          by_cases h : x i < 0 <;> simp [candidateValue,candidateDirection,maskSign,s,realSign,h]
        refine ⟨s,none,by rw [hs']; exact hs,d,?_⟩
        simpa [supportExtend,hp,hq] using (candidateValue_ne_zero b s none ⟨Sum.inr d,hq⟩).symm
      · simp [supportExtend,hp,hq] at hd
  · rintro ⟨s,o,hs,d,hd⟩
    let x := candidateValue b s o
    refine ⟨fun i => (x i : ℝ),fun i => ?_,?_,d,?_⟩
    · change (x i : ℝ) ≠ 0
      have he : x i ≠ 0 := candidateValue_ne_zero b s o i
      exact_mod_cast he
    · intro j
      have he := hs j
      change (∏ i, (x i : ℝ)^A j i) = (η j : ℝ)
      exact_mod_cast he
    · have hcast (t : D ⊕ D) :
          supportExtend U (fun i => (x i : ℝ)) t = ((supportExtend U x t : ℚ) : ℝ) := by
        by_cases h : t ∈ U <;> simp [supportExtend,h]
      rw [hcast,hcast]
      exact_mod_cast hd

variable [Fintype I] [DecidableEq I]

def supportSlots (α : I → D ⊕ D → ℕ) (U : Finset (D ⊕ D)) : Finset I :=
  Finset.univ.filter fun i => ∀ t, t ∉ U → α i t = 0

omit [DecidableEq I] in
theorem supportSlots_eq_surviving {K : Type*} [Field K] [DecidableEq K]
    (α : I → D ⊕ D → ℕ) (U : Finset (D ⊕ D)) (x : U → K)
    (hx : ∀ i, x i ≠ 0) :
    supportSlots α U = survivingSlots (monomialRows α (supportExtend U x)) := by
  classical
  ext i
  simp only [supportSlots,survivingSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  change (∀ t ∉ U, α i t=0) ↔ (∏ d, supportExtend U x d ^ α i d) ≠ 0
  rw [monomial_ne_zero_iff]
  simp only [supportExtend_zero_iff U x hx]

theorem support_monomial_eq {K : Type*} [Field K]
    (α : D ⊕ D → ℕ) (U : Finset (D ⊕ D)) (x : U → K)
    (h : ∀ t, t ∉ U → α t=0) :
    (∏ i : U, x i ^ α i) = ∏ i, supportExtend U x i ^ α i := by
  have he := monomial_on_retained_support α (supportExtend U x) (fun t => t∈U) h
  have hval (i : U) : supportExtend U x i.val=x i := by simp [supportExtend,i.property]
  simp_rw [hval] at he
  convert he using 1
  congr
  exact Subsingleton.elim _ _

def supportLabelRows {T : Finset ℚ} (α : I → D ⊕ D → ℕ)
    (L : PhaseTemplate I T) (U : Finset (D ⊕ D)) : L.1 → U → ℤ :=
  fun i t => (α i t : ℤ) - (α (L.2.1 i) t : ℤ)

theorem interpretedLabel_support_iff (α : I → D ⊕ D → ℕ) (T : Finset ℚ)
    (L : PhaseTemplate I T) :
    interpretedLabel (Rat.castHom ℝ) α T L ↔
      ∃ U : Finset (D ⊕ D), supportSlots α U = L.1 ∧
        ∃ x : U → ℝ, (∀ i, x i ≠ 0) ∧
          laurentRows (supportLabelRows α L U) (fun i => ((L.2.2 i).val : ℝ)) x ∧
          ∃ d : D, supportExtend U x (Sum.inl d) ≠ supportExtend U x (Sum.inr d) := by
  classical
  constructor
  · rintro ⟨X,Y,hXY,hS,hrows⟩
    let z := Sum.elim X Y
    let U := Finset.univ.filter (fun t : D ⊕ D => z t ≠ 0)
    let x : U → ℝ := fun t => z t
    have hx (t : U) : x t ≠ 0 := (Finset.mem_filter.mp t.property).2
    have he : supportExtend U x = z := by
      funext t
      by_cases h : z t=0 <;> simp [supportExtend,U,x,h]
    have hslots : supportSlots α U = L.1 := by
      rw [supportSlots_eq_surviving α U x hx,he]
      exact hS
    have hmon (i : L.1) : (∏ t : U, x t ^ α i t) = monomialRows α z i := by
      have hz : ∀ t, t ∉ U → α i t=0 :=
        (Finset.mem_filter.mp (show i.val ∈ supportSlots α U by rw [hslots]; exact i.property)).2
      rw [← he]
      exact support_monomial_eq (α i) U x hz
    refine ⟨U,hslots,x,hx,?_,?_⟩
    · intro i
      apply (laurent_monomial_ratio x hx (fun t => α i t)
        (fun t => α (L.2.1 i) t) ((L.2.2 i).val : ℝ)).mpr
      rw [hmon i,hmon (L.2.1 i)]
      exact hrows i
    · have hd : ∃ d, X d ≠ Y d := by
        by_contra! hh
        exact hXY (funext hh)
      obtain ⟨d,hd⟩ := hd
      exact ⟨d,by simpa [he,z] using hd⟩
  · rintro ⟨U,hslot,x,hx,hrow,d,hd⟩
    let z := supportExtend U x
    let X := fun d => z (Sum.inl d)
    let Y := fun d => z (Sum.inr d)
    have he : Sum.elim X Y=z := by funext t; cases t <;> rfl
    have hmon (i : L.1) : (∏ t : U, x t ^ α i t) = monomialRows α z i := by
      have hz : ∀ t, t ∉ U → α i t=0 :=
        (Finset.mem_filter.mp (show i.val ∈ supportSlots α U by rw [hslot]; exact i.property)).2
      exact support_monomial_eq (α i) U x hz
    refine ⟨X,Y,fun h => hd (congrFun h d),?_,?_⟩
    · rw [he,← supportSlots_eq_surviving α U x hx,hslot]
    · intro i
      rw [he,← hmon i,← hmon (L.2.1 i)]
      exact (laurent_monomial_ratio x hx (fun t => α i t)
        (fun t => α (L.2.1 i) t) ((L.2.2 i).val : ℝ)).mp (hrow i)

def checkLabelSupport [Fintype B] [DecidableEq B] (α : I → D ⊕ D → ℕ)
    (T : Finset ℚ) (L : PhaseTemplate I T) (U : Finset (D ⊕ D))
    (b : B → U → ℤ) : Bool :=
  decide (supportSlots α U=L.1 ∧ ∃ (s : U → Bool) (o : Option B),
    (∀ i : L.1, (∏ t : U, candidateValue b s o t ^ supportLabelRows α L U i t)= (L.2.2 i).val) ∧
    ∃ d : D, supportExtend U (candidateValue b s o) (Sum.inl d) ≠
      supportExtend U (candidateValue b s o) (Sum.inr d))

theorem checkLabelSupport_iff [Fintype B] [DecidableEq B] (α : I → D ⊕ D → ℕ)
    (T : Finset ℚ) (L : PhaseTemplate I T) (hT : ∀ t ∈ T, t=-1 ∨ t=1)
    (U : Finset (D ⊕ D)) (b : B → U → ℤ)
    (hb : ∀ k, rowKernel (supportLabelRows α L U) (b k))
    (hspan : ∀ v : U → ℚ, rowKernel (supportLabelRows α L U) v →
      ∃ c : B → ℚ, ∀ i, v i=∑ k, c k*(b k i : ℚ)) :
    checkLabelSupport α T L U b=true ↔ supportSlots α U=L.1 ∧
      ∃ x : U → ℝ, (∀ i, x i ≠ 0) ∧
        laurentRows (supportLabelRows α L U) (fun i => ((L.2.2 i).val : ℝ)) x ∧
        ∃ d : D, supportExtend U x (Sum.inl d) ≠ supportExtend U x (Sum.inr d) := by
  classical
  rw [finite_supported_direction_test U (supportLabelRows α L U) (fun i => (L.2.2 i).val)
    (fun i => hT _ (L.2.2 i).property) b hb hspan]
  simp [checkLabelSupport,laurentRows]

/-- One checkable rational kernel decomposition on every possible
    coordinate support. All types are finite and the entries are exact. -/
structure SupportKernelData (L : PhaseTemplate I signedRoots) where
  n : Finset (D ⊕ D) → ℕ
  b : (U : Finset (D ⊕ D)) → Fin (n U) → U → ℤ
  c : (U : Finset (D ⊕ D)) → Fin (n U) → U → ℚ
  d : (U : Finset (D ⊕ D)) → U → L.1 → ℚ

def supportCertificatesValid (α : I → D ⊕ D → ℕ) (L : PhaseTemplate I signedRoots)
    (P : SupportKernelData (D := D) L) : Prop :=
  ∀ U, checkKernelCertificate (supportLabelRows α L U) (P.b U) (P.c U) (P.d U)=true

def checkSignedLabel (α : I → D ⊕ D → ℕ) (L : PhaseTemplate I signedRoots)
    (P : SupportKernelData (D := D) L) : Bool :=
  decide (∃ U : Finset (D ⊕ D),
    checkKernelCertificate (supportLabelRows α L U) (P.b U) (P.c U) (P.d U)=true ∧
      checkLabelSupport α signedRoots L U (P.b U)=true)

/-- An accepted label is always valid, even with malicious or incomplete
    certificate data at other supports. -/
theorem checkSignedLabel_sound (α : I → D ⊕ D → ℕ) (L : PhaseTemplate I signedRoots)
    (P : SupportKernelData (D := D) L) (h : checkSignedLabel α L P=true) :
    labelAdmissible α signedRoots L := by
  classical
  have h' : ∃ U : Finset (D ⊕ D),
      checkKernelCertificate (supportLabelRows α L U) (P.b U) (P.c U) (P.d U)=true ∧
        checkLabelSupport α signedRoots L U (P.b U)=true := by
    simpa [checkSignedLabel] using h
  obtain ⟨U,hc,hs⟩ := h'
  obtain ⟨hb,hspan⟩ := kernel_certificate_sound _ _ _ _
    ((checkKernelCertificate_iff _ _ _ _).mp hc)
  have hw := (checkLabelSupport_iff α signedRoots L signedRoots_values U (P.b U) hb hspan).mp hs
  exact (real_label_rational_witness α signedRoots L signedRoots_values).mp
    ((interpretedLabel_support_iff α signedRoots L).mpr ⟨U,hw⟩)

/-- A complete family of checked decompositions decides the whole signed
    label, including zero coordinates and non-diagonal witnesses. -/
theorem checkSignedLabel_iff (α : I → D ⊕ D → ℕ) (L : PhaseTemplate I signedRoots)
    (P : SupportKernelData (D := D) L) (hP : supportCertificatesValid α L P) :
    checkSignedLabel α L P=true ↔ labelAdmissible α signedRoots L := by
  classical
  constructor
  · exact checkSignedLabel_sound α L P
  · intro h
    obtain ⟨U,hw⟩ := (interpretedLabel_support_iff α signedRoots L).mp
      ((real_label_rational_witness α signedRoots L signedRoots_values).mpr h)
    have hc := hP U
    obtain ⟨hb,hspan⟩ := kernel_certificate_sound _ _ _ _
      ((checkKernelCertificate_iff _ _ _ _).mp hc)
    have hs := (checkLabelSupport_iff α signedRoots L signedRoots_values U (P.b U) hb hspan).mpr hw
    have h' : ∃ U : Finset (D ⊕ D),
        checkKernelCertificate (supportLabelRows α L U) (P.b U) (P.c U) (P.d U)=true ∧
          checkLabelSupport α signedRoots L U (P.b U)=true := ⟨U,hc,hs⟩
    simpa [checkSignedLabel] using h'

omit [Fintype D] [Fintype I] in
theorem exists_valid_support_data (α : I → D ⊕ D → ℕ) (L : PhaseTemplate I signedRoots) :
    ∃ P : SupportKernelData (D := D) L, supportCertificatesValid α L P := by
  classical
  choose n b c d h using (fun U : Finset (D ⊕ D) =>
    exists_checked_kernel_certificate (supportLabelRows α L U))
  exact ⟨⟨n,b,c,d⟩,h⟩

section Catalogue
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Fintype J]

def checkRationalLabelZero (a : J → I → K) (L : PhaseTemplate I signedRoots) : Bool :=
  decide (∀ j : J, ∀ k : L.1,
    (∑ i ∈ Finset.univ.filter (fun i : L.1 => L.2.1 i=k),
      a j i*((L.2.2 i).val : K))=0)

theorem checkRationalLabelZero_iff (a : J → I → K) (L : PhaseTemplate I signedRoots) :
    checkRationalLabelZero a L=true ↔ rationalLabelZero a signedRoots L := by
  simp only [checkRationalLabelZero,decide_eq_true_eq,rationalLabelZero]

/-- With rational support certificates supplied for each template, the
    catalogue is evaluated using exact coefficients in K. -/
def checkSignedCatalogue (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L) : Bool :=
  decide (∃ L : PhaseTemplate I signedRoots,
    checkSignedLabel α L (P L)=true ∧ checkRationalLabelZero a L=true)

theorem checkSignedCatalogue_sound (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L)
    (h : checkSignedCatalogue α a P=true) :
    ∃ L : PhaseTemplate I signedRoots,
      labelAdmissible α signedRoots L ∧ rationalLabelZero a signedRoots L := by
  have h' : ∃ L : PhaseTemplate I signedRoots,
      checkSignedLabel α L (P L)=true ∧ checkRationalLabelZero a L=true := by
    simpa only [checkSignedCatalogue,decide_eq_true_eq] using h
  obtain ⟨L,hL,hz⟩ := h'
  exact ⟨L,checkSignedLabel_sound α L (P L) hL,(checkRationalLabelZero_iff a L).mp hz⟩

theorem checkSignedCatalogue_iff (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L)
    (hP : ∀ L, supportCertificatesValid α L (P L)) :
    checkSignedCatalogue α a P=true ↔
      ∃ L : PhaseTemplate I signedRoots,
        labelAdmissible α signedRoots L ∧ rationalLabelZero a signedRoots L := by
  simp only [checkSignedCatalogue,decide_eq_true_eq,checkSignedLabel_iff α _ _ (hP _),
    checkRationalLabelZero_iff]

/-- Validate every template and every support. This is necessary before
    reporting a negative catalogue decision as a certified absence of
    persistent collisions. -/
def checkCatalogueCertificates (α : I → D ⊕ D → ℕ)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L) : Bool :=
  decide (∀ (L : PhaseTemplate I signedRoots) (U : Finset (D ⊕ D)),
    checkKernelCertificate (supportLabelRows α L U) ((P L).b U)
      ((P L).c U) ((P L).d U)=true)

theorem checkCatalogueCertificates_iff (α : I → D ⊕ D → ℕ)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L) :
    checkCatalogueCertificates α P=true ↔ ∀ L, supportCertificatesValid α L (P L) := by
  simp only [checkCatalogueCertificates,decide_eq_true_eq,supportCertificatesValid]

def verifiedCatalogue (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L) : Option Bool :=
  if checkCatalogueCertificates α P then some (checkSignedCatalogue α a P) else none

/-- A returned yes or no is exact. Incomplete or malformed certificate
    families are reported separately as none, never silently as no. -/
theorem verifiedCatalogue_correct (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L)
    (v : Bool) (h : verifiedCatalogue α a P=some v) :
    v=true ↔ ∃ L : PhaseTemplate I signedRoots,
      labelAdmissible α signedRoots L ∧ rationalLabelZero a signedRoots L := by
  unfold verifiedCatalogue at h
  split at h
  · rename_i hp
    have hv : checkSignedCatalogue α a P=v := Option.some.inj h
    rw [← hv]
    exact checkSignedCatalogue_iff α a P ((checkCatalogueCertificates_iff α P).mp hp)
  · contradiction

omit [CharZero K] in
theorem exists_verified_catalogue (α : I → D ⊕ D → ℕ) (a : J → I → K) :
    ∃ (P : (L : PhaseTemplate I signedRoots) → SupportKernelData (D := D) L) (v : Bool),
      verifiedCatalogue α a P=some v := by
  classical
  choose P h using (fun L : PhaseTemplate I signedRoots => exists_valid_support_data α L)
  have hp := (checkCatalogueCertificates_iff α P).mpr h
  exact ⟨P,checkSignedCatalogue α a P,by simp [verifiedCatalogue,hp]⟩

end Catalogue
end Nightfall.Recoverability
