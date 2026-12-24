import CMS3
import DRP9

/-! # Monograph Section 3: proofs -/

open scoped TensorProduct

namespace Nightfall.Monograph

open Nightfall.Realization

section Gen
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- For any two subspaces, the obstruction of the images measured against the image of the
intersection is the space of mixed relations. -/
theorem relation_iso (T : V →ₗ[K] W) (P Q S : Submodule K V) (P' Q' R' : Submodule K W)
    (h1 : P.map T = P') (h2 : Q.map T = Q') (h3 : (P ⊓ Q).map T = R') (h4 : P ⊔ Q = S) :
    ∃ e : Ob P' Q' R' ≃ₗ[K] (↥(LinearMap.ker T ⊓ S) ⧸
        ((LinearMap.ker T ⊓ P) ⊔ (LinearMap.ker T ⊓ Q)).submoduleOf (LinearMap.ker T ⊓ S)),
      ∀ p ∈ P, ∀ q ∈ Q, ∀ (h : T p ∈ P' ⊓ Q') (h' : p - q ∈ LinearMap.ker T ⊓ S),
        e (Submodule.Quotient.mk ⟨T p, h⟩) = Submodule.Quotient.mk ⟨p - q, h'⟩ := by
  subst h1 h2 h3 h4
  obtain ⟨ι, f, g, -, -, hg, -, -, e2, hs⟩ :=
    obstruction_transport T P Q (P ⊓ Q) inf_le_left inf_le_right
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := (e2 y).1 hy
    obtain ⟨x, hx, rfl⟩ := sub_mk_surj z
    rw [(sub_mk_zero hx).2 hx, map_zero]
  refine ⟨LinearEquiv.ofBijective g ⟨hi, hs⟩, fun p hp q hq h h' => ?_⟩
  have h0 : T (p - q) = 0 := h'.1
  exact hg p hp q hq (by rwa [map_sub, sub_eq_zero] at h0) h h'

theorem finrank_quot [FiniteDimensional K V] {A B : Submodule K V} (h : A ≤ B) :
    (Module.finrank K (↥B ⧸ A.submoduleOf B) : ℤ) = Module.finrank K B - Module.finrank K A := by
  have h1 := Submodule.finrank_quotient_add_finrank (A.submoduleOf B)
  have h2 := (Submodule.submoduleOfEquivOfLe h).finrank_eq
  omega

theorem finrank_ob [FiniteDimensional K V] {P Q R : Submodule K V} (h : R ≤ P ⊓ Q) :
    (Module.finrank K (Ob P Q R) : ℤ) = Module.finrank K ↥(P ⊓ Q) - Module.finrank K R :=
  finrank_quot h

theorem obMap_eq (T : V →ₗ[K] W) (P Q R : Submodule K V)
    (f : Ob P Q R →ₗ[K] Ob (P.map T) (Q.map T) (R.map T))
    (hf : ∀ i (h : i ∈ P ⊓ Q) (h' : T i ∈ P.map T ⊓ Q.map T), f (Submodule.Quotient.mk ⟨i, h⟩) =
      Submodule.Quotient.mk ⟨T i, h'⟩) : f = obMap T le_rfl le_rfl le_rfl := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
  rw [hf x hx ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩]; rfl

end Gen

theorem proof_3_relations : claim_3_relations := by
  intro K X V _ _ _ φ A B P Q R
  have hs : ∀ S : Set X, (Finsupp.supported K K S).map (Finsupp.linearCombination K φ) =
      Submodule.span K (φ '' S) := fun S => (Finsupp.span_image_eq_map_linearCombination K S).symm
  obtain ⟨e, he⟩ := relation_iso (Finsupp.linearCombination K φ) (Finsupp.supported K K A)
    (Finsupp.supported K K B) (Finsupp.supported K K (A ∪ B)) P Q R (hs A) (hs B)
    (by rw [← Finsupp.supported_inter]; exact hs _) (Finsupp.supported_union A B).symm
  exact ⟨e, he⟩

theorem transport_dim {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) (P Q R : Submodule K V)
    (hR : R ≤ P ⊓ Q) : (Module.finrank K (Ob (P.map T) (Q.map T) (R.map T)) : ℤ) =
      Module.finrank K (Ob P Q R) - annih T P Q R + creat T P Q := by
  obtain ⟨ι, f, g, -, -, -, h4, h5, h6, h7⟩ := obstruction_transport T P Q R
    (hR.trans inf_le_left) (hR.trans inf_le_right)
  have : FiniteDimensional K ↥(P.map T ⊓ Q.map T) :=
    Submodule.finiteDimensional_of_le (inf_le_left : P.map T ⊓ Q.map T ≤ P.map T)
  have h := four_exact ι f g h4 h5 h6 h7
  rw [finrank_quot (inf_le_inf_left _ hR), finrank_quot (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))] at h
  exact h

theorem proof_3_1 : claim_3_1 := by
  intro K V W _ _ _ _ _ T
  refine ⟨fun X φ A => ?_, fun P Q R hR N D f => ?_⟩
  · rw [Submodule.map_span, Set.image_comp]
  obtain ⟨ι, f', g, h1, h2, h3, h4, h5, h6, h7⟩ := obstruction_transport T P Q R
    (hR.trans inf_le_left) (hR.trans inf_le_right)
  have hf : f' = f := obMap_eq T P Q R f' h2
  rw [hf] at h5 h6
  refine ⟨⟨ι, g, h1, h3, h4, h5, h6, h7⟩, ⟨fun h => ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩⟩, ?_⟩,
    fun _ => transport_dim T P Q R hR, fun h => ?_⟩
  · exact h4 (h.1 (((h5 (ι a)).2 ⟨a, rfl⟩).trans ((h5 (ι b)).2 ⟨b, rfl⟩).symm))
  · have h0 : ∀ y, g y = 0 := fun y => (h6 y).2 (h.2 y)
    obtain ⟨a, rfl⟩ := h7 a
    obtain ⟨b, rfl⟩ := h7 b
    rw [h0, h0]
  · rintro ⟨h8, h9⟩
    refine ⟨?_, fun y => (h6 y).1 (Subsingleton.elim _ _)⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := (h5 y).1 hy
    rw [Subsingleton.elim z 0, map_zero]
  · have hz : ∀ S : Submodule K V, S ≤ P ⊔ Q → N ⊓ S = ⊥ := fun S hS =>
      (h.mono_right hS).eq_bot
    have a1 := hz (P ⊓ Q) (inf_le_left.trans le_sup_left)
    have a2 := hz R (hR.trans (inf_le_left.trans le_sup_left))
    have a3 := hz (P ⊔ Q) le_rfl
    have a4 := hz P le_sup_left
    have a5 := hz Q le_sup_right
    constructor
    · show (Module.finrank K ↥(N ⊓ (P ⊓ Q)) : ℤ) - Module.finrank K ↥(N ⊓ R) = 0
      rw [a1, a2, sub_self]
    · show (Module.finrank K ↥(N ⊓ (P ⊔ Q)) : ℤ) - Module.finrank K ↥((N ⊓ P) ⊔ (N ⊓ Q)) = 0
      rw [a3, a4, a5, bot_sup_eq, sub_self]

section Example
variable {K : Type} [Field K]

theorem mem_ln₁ {x : K × K} : x ∈ ln₁ K ↔ x.2 = 0 := by
  rw [ln₁, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro h; exact ⟨x.1, by ext <;> simp [h]⟩

theorem mem_ln₂ {x : K × K} : x ∈ ln₂ K ↔ x.1 = 0 := by
  rw [ln₂, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro h; exact ⟨x.2, by ext <;> simp [h]⟩

theorem ln_inf : ln₁ K ⊓ ln₂ K = ⊥ := by
  ext x
  rw [Submodule.mem_inf, mem_ln₁, mem_ln₂, Submodule.mem_bot, Prod.ext_iff]
  exact and_comm

theorem finrank_ln₁ : Module.finrank K (ln₁ K) = 1 :=
  finrank_span_singleton (by simp)

theorem finrank_ob_bot {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (T : V →ₗ[K] W) (P Q : Submodule K V) :
    (Module.finrank K (Ob P Q ⊥) : ℤ) = Module.finrank K ↥(P ⊓ Q) ∧
    annih T P Q ⊥ = Module.finrank K ↥(LinearMap.ker T ⊓ (P ⊓ Q)) := by
  constructor
  · rw [finrank_ob bot_le, finrank_bot]; simp
  · rw [annih, inf_bot_eq, finrank_bot]; simp

end Example

theorem proof_3_2 : claim_3_2 := by
  intro K _
  have m1 : (ln₁ K).map (addT K) = ⊤ := by
    rw [eq_top_iff]; intro c _
    exact ⟨(c, 0), mem_ln₁.2 rfl, by simp [addT]⟩
  have m2 : (ln₂ K).map (addT K) = ⊤ := by
    rw [eq_top_iff]; intro c _
    exact ⟨(0, c), mem_ln₂.2 rfl, by simp [addT]⟩
  have m3 : (ln₁ K).map (sndT K) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
    exact mem_ln₁.1 hx
  have k3 : LinearMap.ker (sndT K) = ln₁ K := by
    ext x; rw [mem_ln₁, LinearMap.mem_ker]; rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := finrank_ob_bot (addT K) (ln₁ K) (ln₂ K)
    have h3 := transport_dim (addT K) (ln₁ K) (ln₂ K) ⊥ bot_le
    have h4 : (Module.finrank K (Ob ((ln₁ K).map (addT K)) ((ln₂ K).map (addT K))
        ((⊥ : Submodule K (K × K)).map (addT K))) : ℤ) = 1 := by
      rw [Submodule.map_bot, (finrank_ob_bot (LinearMap.id : K →ₗ[K] K) _ _).1, m1, m2, inf_idem,
        finrank_top, Module.finrank_self]; rfl
    rw [ln_inf, finrank_bot] at h1
    rw [ln_inf, inf_bot_eq, finrank_bot] at h2
    refine ⟨by exact_mod_cast h1, by exact_mod_cast h4, by simpa using h2, ?_⟩
    rw [h4, h1, h2] at h3
    push_cast at h3; linarith
  · obtain ⟨h1, h2⟩ := finrank_ob_bot (sndT K) (ln₁ K) (ln₁ K)
    have h3 := transport_dim (sndT K) (ln₁ K) (ln₁ K) ⊥ bot_le
    have h4 : (Module.finrank K (Ob ((ln₁ K).map (sndT K)) ((ln₁ K).map (sndT K))
        ((⊥ : Submodule K (K × K)).map (sndT K))) : ℤ) = 0 := by
      rw [Submodule.map_bot, (finrank_ob_bot (LinearMap.id : K →ₗ[K] K) _ _).1, m3, inf_idem,
        finrank_bot]; rfl
    rw [inf_idem, finrank_ln₁] at h1
    rw [inf_idem, k3, inf_idem, finrank_ln₁] at h2
    refine ⟨by exact_mod_cast h1, by exact_mod_cast h4, by simpa using h2, ?_⟩
    rw [h4, h1, h2] at h3
    push_cast at h3; linarith
  · intro T P Q
    have hI : P ⊓ Q = Submodule.span K {((0, 0), (1, 0))} := by
      ext ⟨x, y⟩
      rw [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_prod, Submodule.mem_span_singleton]
      simp only [mem_ln₁, mem_ln₂]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, -⟩⟩
        refine ⟨y.1, ?_⟩
        ext <;> simp [a, b, c]
      · rintro ⟨c, h⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have e1 : x = 0 := by rw [← h1]; ext <;> simp
        have e2 : y.2 = 0 := by rw [← h2]; simp
        rw [e1]; exact ⟨⟨rfl, e2⟩, ⟨rfl, e2⟩⟩
    have hN : LinearMap.ker T ⊓ (P ⊓ Q) = P ⊓ Q := by
      refine inf_eq_right.2 ?_
      rw [hI, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      show ((0:K) + 0, (0:K)) = 0
      rw [add_zero]; rfl
    have mP : P.map T = Submodule.span K {(1, 0)} := by
      ext ⟨a, b⟩
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨⟨x, y⟩, h, hxy⟩
        have h2 := mem_ln₁.1 h.2
        have e1 : x.1 + x.2 = a := (Prod.ext_iff.1 hxy).1
        have e2 : y.2 = b := (Prod.ext_iff.1 hxy).2
        have h2 : y.2 = 0 := h2
        refine ⟨a, ?_⟩
        ext <;> simp [← e2, h2]
      · rintro ⟨c, h⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine ⟨((c, 0), (0, 0)), ⟨mem_ln₁.2 rfl, mem_ln₁.2 rfl⟩, ?_⟩
        rw [← h]
        show (c + 0, (0:K)) = _
        ext <;> simp
    have mQ : Q.map T = Submodule.span K {(1, 0)} := by
      ext ⟨a, b⟩
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨⟨x, y⟩, h, hxy⟩
        have h2 := mem_ln₁.1 h.2
        have e2 : y.2 = b := (Prod.ext_iff.1 hxy).2
        have h2 : y.2 = 0 := h2
        refine ⟨a, ?_⟩
        ext <;> simp [← e2, h2]
      · rintro ⟨c, h⟩
        refine ⟨((0, c), (0, 0)), ⟨mem_ln₂.2 rfl, mem_ln₁.2 rfl⟩, ?_⟩
        rw [← h]
        show (0 + c, (0:K)) = _
        ext <;> simp
    have f1 : Module.finrank K ↥(P ⊓ Q) = 1 := by
      rw [hI]; exact finrank_span_singleton (by simp)
    obtain ⟨h1, h2⟩ := finrank_ob_bot T P Q
    have h3 := transport_dim T P Q ⊥ bot_le
    have h4 : (Module.finrank K (Ob (P.map T) (Q.map T) ((⊥ : Submodule K _).map T)) : ℤ) = 1 := by
      rw [Submodule.map_bot, (finrank_ob_bot (LinearMap.id : K × K →ₗ[K] K × K) _ _).1, mP, mQ,
        inf_idem, finrank_span_singleton (by simp)]; rfl
    rw [f1] at h1
    rw [hN, f1] at h2
    refine ⟨by exact_mod_cast h1, by exact_mod_cast h4, by simpa using h2, ?_, ?_⟩
    · rw [h4, h1, h2] at h3
      push_cast at h3; linarith
    · refine LinearMap.ext fun y => ?_
      obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
      have h5 : T x = 0 := by rw [← hN] at hx; exact hx.1
      refine (sub_mk_zero (R := (⊥ : Submodule K _).map T) (x := T x)
        ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩).2 ?_
      rw [h5]; exact Submodule.zero_mem _

theorem ob_congr {K V : Type} [Field K] [AddCommGroup V] [Module K V] {P Q R P' Q' R' : Submodule K V}
    (h1 : P = P') (h2 : Q = Q') (h3 : R = R') :
    Module.finrank K (Ob P Q R) = Module.finrank K (Ob P' Q' R') := by subst h1 h2 h3; rfl

theorem proof_3_3 : claim_3_3 := by
  constructor
  · intro K _ V _ _ _ T P Q R hR t
    induction t with
    | zero =>
      rw [Finset.sum_range_zero, add_zero]
      exact_mod_cast ob_congr (Submodule.map_id P) (Submodule.map_id Q) (Submodule.map_id R)
    | succ t ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have h1 := transport_dim (T t) (P.map (stage T t)) (Q.map (stage T t)) (R.map (stage T t))
        ((Submodule.map_mono hR).trans (Submodule.map_inf_le _))
      have h2 : ∀ S : Submodule K (V 0), S.map (stage T (t + 1)) = (S.map (stage T t)).map (T t) :=
        fun S => Submodule.map_comp _ _ S
      have h3 := ob_congr (h2 P) (h2 Q) (h2 R)
      rw [h3, h1]; ring
  · intro K V W Z _ _ _ _ _ _ _ T S P Q R h1 h2 h3
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
    rfl

theorem finrank_exact {K A B C : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup C] [Module K C] [FiniteDimensional K B] (i : A →ₗ[K] B)
    (p : B →ₗ[K] C) (h1 : Function.Injective i) (h2 : Function.Exact i p)
    (h3 : Function.Surjective p) :
    Module.finrank K B = Module.finrank K A + Module.finrank K C := by
  have a1 := LinearMap.finrank_range_of_inj h1
  have a2 := p.finrank_range_add_finrank_ker
  rw [h2.linearMap_ker_eq, a1, LinearMap.range_eq_top.2 h3, finrank_top] at a2
  omega

theorem proof_3_4 : claim_3_4 := by
  refine ⟨proof_9_2, ?_⟩
  intro K X₁ X₂ V₁ V₂ _ _ _ _ _ _ _ φ₁ φ₂ A₁ B₁ A₂ B₂ φ₁₂ r₁ r₂ o₁ o₂
  obtain ⟨ι, θ, -, -, h1, h2, h3⟩ := proof_9_2 K X₁ X₂ V₁ V₂ φ₁ φ₂ A₁ B₁ A₂ B₂
  have h := finrank_exact ι θ h1 h2 h3
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct] at h
  have hR : Submodule.span K (φ₂ '' (A₂ ∩ B₂)) ≤
      Submodule.span K (φ₂ '' A₂) ⊓ Submodule.span K (φ₂ '' B₂) :=
    le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  have h4 : Module.finrank K ↥(Submodule.span K (φ₂ '' A₂) ⊓ Submodule.span K (φ₂ '' B₂)) =
      r₂ + o₂ := by
    have := finrank_ob hR
    omega
  rw [h4] at h
  exact h.trans (by ring)

theorem proof_3_certificate : claim_3_certificate := proof_9_3

end Nightfall.Monograph
