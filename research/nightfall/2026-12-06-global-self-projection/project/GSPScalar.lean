import GSPClosure

namespace Nightfall.GSP.Scalar

open scoped BigOperators

variable {K I G B : Type} [Field K] [DecidableEq G]

def diagonal (group : I → G) (lam : B → G → K) (b : B) (v : I → K) :
    I → K := fun i => lam b (group i) * v i

def projection (group : I → G) (g : G) (v : I → K) : I → K :=
  fun i => if group i=g then v i else 0

/-- The interpolation step kills one entire signature group and leaves
the chosen group unchanged. It is a linear combination of one allowed
diagonal mode and the identity. -/
def kill (group : I → G) (lam : B → G → K) (b : B)
    (g h : G) (v : I → K) : I → K :=
  (lam b g-lam b h)⁻¹ • (diagonal group lam b v - lam b h • v)

theorem kill_mem (group : I → G) (lam : B → G → K)
    (W : Submodule K (I → K))
    (hW : ∀ b v, v∈W → diagonal group lam b v∈W)
    (b : B) (g h : G) (v : I → K) (hv : v∈W) :
    kill group lam b g h v∈W := by
  exact W.smul_mem _ (W.sub_mem (hW b v hv) (W.smul_mem _ hv))

theorem kill_keep (group : I → G) (lam : B → G → K) (b : B)
    (g h : G) (v : I → K) (i : I) (hi : group i=g)
    (hne : lam b g≠lam b h) :
    kill group lam b g h v i=v i := by
  change (lam b g-lam b h)⁻¹*(lam b (group i)*v i-lam b h*v i)=v i
  rw [hi,← sub_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_mul]

theorem kill_zero (group : I → G) (lam : B → G → K) (b : B)
    (g h : G) (v : I → K) (i : I) (hi : group i=h) :
    kill group lam b g h v i=0 := by
  simp [kill,diagonal,hi,Pi.smul_apply]

theorem kill_preserves_zero (group : I → G) (lam : B → G → K) (b : B)
    (g h : G) (v : I → K) (i : I) (hi : v i=0) :
    kill group lam b g h v i=0 := by
  simp [kill,diagonal,hi,Pi.smul_apply]

/-- Polynomial interpolation from pairwise distinct signatures, in
coordinate form. Induction constructs the product projector; no
assumption of invariance under projectors is made. -/
theorem projection_mem (group : I → G) (lam : B → G → K) [Fintype G]
    (W : Submodule K (I → K))
    (hW : ∀ b v, v∈W → diagonal group lam b v∈W)
    (sep : ∀ g h, g≠h → ∃ b, lam b g≠lam b h)
    (g : G) (v : I → K) (hv : v∈W) :
    projection group g v∈W := by
  classical
  have h : ∀ S : Finset G, g∉S →
      ∃ z∈W, (∀ i, group i=g → z i=v i) ∧
        (∀ i, group i∈S → z i=0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hg
      exact ⟨v,hv,fun i hi => rfl,by simp⟩
    | @insert h S hn ih =>
      intro hg
      have hgh : g≠h := by intro he; subst h; exact hg (Finset.mem_insert_self _ _)
      have hgs : g∉S := fun hm => hg (Finset.mem_insert_of_mem hm)
      obtain ⟨z,hz,hkeep,hzero⟩ := ih hgs
      obtain ⟨b,hb⟩ := sep g h hgh
      refine ⟨kill group lam b g h z,kill_mem group lam W hW b g h z hz,?_,?_⟩
      · intro i hi
        rw [kill_keep group lam b g h z i hi hb, hkeep i hi]
      · intro i hi
        rcases Finset.mem_insert.mp hi with he|he
        · exact kill_zero group lam b g h z i he
        · exact kill_preserves_zero group lam b g h z i (hzero i he)
  obtain ⟨z,hz,hkeep,hzero⟩ := h (Finset.univ.erase g) (by simp)
  have he : z=projection group g v := by
    funext i
    by_cases hi : group i=g
    · simpa [projection,hi] using hkeep i hi
    · simpa [projection,hi] using hzero i (by simp [hi])
  rw [←he]
  exact hz

theorem projection_sum [Fintype G] (group : I → G) (v : I → K) :
    (∑ g : G, projection group g v)=v := by
  classical
  funext i
  simp [Finset.sum_apply,projection]

/-- Strong grouped closure = least full row space closed under each
original mode and group projector. The scalar-enlarged word space is
defined independently as the least space stable under original and
diagonal modes. The two feasible-space predicates are equivalent. -/
theorem stability_equiv [Fintype G]
    (group : I → G) (lam : B → G → K)
    (sep : ∀ g h, g≠h → ∃ b, lam b g≠lam b h)
    (W : Submodule K (I → K)) :
    (∀ b v, v∈W → diagonal group lam b v∈W) ↔
    (∀ g v, v∈W → projection group g v∈W) := by
  constructor
  · intro h g v hv
    exact projection_mem group lam W h sep g v hv
  · intro h b v hv
    have he : diagonal group lam b v =
        ∑ g : G, lam b g • projection group g v := by
      classical
      funext i
      simp [diagonal,projection,Finset.sum_apply,Pi.smul_apply]
    rw [he]
    exact W.sum_mem (fun g hg => W.smul_mem _ (h g v hv))

def closedFamily {A : Type}
    (C : Submodule K (I → K)) (M : A → (I → K) →ₗ[K] (I → K))
    (W : Submodule K (I → K)) : Prop :=
  C≤W ∧ ∀ a v, v∈W → M a v∈W

noncomputable def scalarSpace {A : Type} (C : Submodule K (I → K))
    (M : A → (I → K) →ₗ[K] (I → K))
    (group : I → G) (lam : B → G → K) : Submodule K (I → K) :=
  sInf {W | closedFamily C M W ∧
    ∀ b v, v∈W → diagonal group lam b v∈W}

noncomputable def groupedSpace {A : Type} (C : Submodule K (I → K))
    (M : A → (I → K) →ₗ[K] (I → K))
    (group : I → G) : Submodule K (I → K) :=
  sInf {W | closedFamily C M W ∧
    ∀ g v, v∈W → projection group g v∈W}

/-- Exact invariant-subspace part of Theorem 4.2, including non-singleton
signature classes, and independent of the original mode family. -/
theorem exact_intervention_architecture [Fintype G] {A : Type}
    (C : Submodule K (I → K)) (M : A → (I → K) →ₗ[K] (I → K))
    (group : I → G) (lam : B → G → K)
    (sep : ∀ g h, g≠h → ∃ b, lam b g≠lam b h) :
    scalarSpace C M group lam = groupedSpace C M group := by
  unfold scalarSpace groupedSpace
  congr 1
  ext W
  exact and_congr_right (fun _ => stability_equiv group lam sep W)

/-- Exact signature alphabet cardinality condition, both directions.
This is a finite combinatorial theorem, not a logarithm approximation. -/
theorem signature_count {Node Alphabet Mode : Type}
    [Fintype Node] [Fintype Alphabet] [Fintype Mode] :
    (∃ f : Node → Mode → Alphabet, Function.Injective f) ↔
      Fintype.card Node ≤ Fintype.card Alphabet ^ Fintype.card Mode := by
  classical
  rw [← Fintype.card_fun]
  constructor
  · rintro ⟨f,hf⟩
    exact Fintype.card_le_of_injective f hf
  · intro h
    let eN := Fintype.equivFin Node
    let eA := Fintype.equivFin (Mode → Alphabet)
    exact ⟨fun x => eA.symm (Fin.castLE h (eN x)),
      eA.symm.injective.comp ((Fin.castLE_injective h).comp eN.injective)⟩

/-- With a single allowed nonzero scalar, all signatures coincide
regardless of the number of modes. -/
theorem singleton_alphabet_obstruction {Node Mode Alphabet : Type}
    [Subsingleton Alphabet] (x y : Node) (hne : x≠y) :
    ¬ ∃ f : Node → Mode → Alphabet, Function.Injective f := by
  rintro ⟨f,hf⟩
  exact hne (hf (funext fun _ => Subsingleton.elim _ _))

end Nightfall.GSP.Scalar
