import RootAnalytic

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Exact unresolved analytic proposition from Lemma 5.1.
This declaration is a proposition, NOT an imported proof or assumption. -/
def ScalarRootClaim : Prop :=
  ∀ (p : Poly I ℝ) (d : ℕ) (B : ℝ), 0<d →
    Degree d p → Bounded p B → (∑ i,rootInfluence p i)≤D d*B

/-- The scalar terminal assembly with the root theorem explicitly exposed.
This must be instantiated by a completed proof of ScalarRootClaim before
it can be used as Theorem 2.3. -/
theorem scalar_from_root (a : I → V) (d Q : ℕ)
    (hroot : ScalarRootClaim (I:=I)) : ScalarClaim a d Q := by
  classical
  intro p B hd hQ hp hb
  by_cases hsmall : Q < Fintype.card I
  · let Γ := D d*W d*B
    have hroot' := hroot (project a d p) d (W d*B) hd
      (project_degree a d p hp) (scalar_projection_bound a d p B hp hb)
    have hΓ : (∑ i,rootInfluence (project a d p) i)≤Γ := by
      simpa [Γ,mul_assoc] using hroot'
    obtain ⟨J,hJ,hr⟩ := observation_from_root_budget a p d Q hp hQ hsmall Γ hΓ
    refine ⟨J,truncate J (project a d p),?_,?_,?_,?_⟩
    · rw [hJ,min_eq_left hsmall.le]
    · intro S hs; simp [truncate,hs]
    · exact truncate_degree J _ d (project_degree a d p hp)
    · exact hr
  · refine ⟨univ,p,?_,?_,hp,?_⟩
    · simp [min_eq_right (Nat.le_of_not_gt hsmall)]
    · intro S hS
      exact False.elim (hS (Finset.subset_univ S))
    · simp [sourceRisk]
      positivity

/-- Fixed-degree loss-test premise as a review target (not an axiom).
The actual polynomial multiplication and independent-cube averaging
bridges are still to be supplied. -/
def LossTestClaim (d : ℕ) : Prop :=
  ∀ (p g : Poly I ℝ), Degree d p → Degree d g →
    ∃ h : Poly I ℝ, Degree (2*d) h ∧
      ∀ x, SignCube x → evaluate h x=(evaluate p x-evaluate g x)^2

/-- Real rank-sensitive observation target before the gamma constant
is bounded asymptotically. P is the actual finite-rank orthogonal projection,
expressed by its algebraic and orthogonality identities. -/
def sphereA (r : ℕ) : ℝ :=
  Real.Gamma ((r:ℝ)/2) / (Real.sqrt Real.pi * Real.Gamma (((r:ℝ)+1)/2))

def HilbertRankClaim (a : I → V) (d Q r : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Poly I E) (B : ℝ) (P : E →ₗ[ℝ] E),
    0<d → 0<Q → Q<Fintype.card I → 0<r →
    Degree d p → Bounded p B →
    Module.finrank ℝ (LinearMap.range P)=r →
    (∀ x,P(P x)=P x) →
    (∀ x y,inner ℝ (P x) (y-P y)=0) →
    (∀ x,‖P x‖≤‖x‖) →
    let μ : E := (Fintype.card (Secret V) : ℝ)⁻¹ •
      ∑ s : Secret V, evaluate p (source a s)
    let τ : ℝ := (∑ s : Secret V,
      ‖(evaluate p (source a s)-P(evaluate p (source a s)))-(μ-P μ)‖^2) /
      (Fintype.card (Secret V):ℝ)
    ∃ J : Finset I, ∃ g : Poly I E,
      J.card=Q ∧ (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤τ+(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*Q)

end
end Nightfall.BinaryCharacterV1
