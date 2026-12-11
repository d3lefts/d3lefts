import PhysicalStatements
import PSDProof

namespace BranchMagic

open Matrix
open scoped ComplexOrder

theorem physical_pauli_complete : physicalPauliComplete := by
  classical
  intro X Y instG instF instD instY A B h₂
  constructor
  · intro h g s
    unfold regionPauli
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (s x * ·) (congrFun (congrFun h x) (x+g))
  · intro h
    ext x z
    let g : X := z-x
    let f : X → ℂ := fun u => regionTrace A u (u+g)-regionTrace B u (u+g)
    have hf (s : AddChar X ℂ) : (∑ u, s u * f u)=0 := by
      simp only [f,mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (h g s)
    have hz := (quotient_fourier X X id f h₂).mp hf x
    have he : (Finset.univ.filter (fun u : X => id u=x))={x} := by
      ext u
      simp
    rw [he,Finset.sum_singleton] at hz
    have hshift : x+g=z := by dsimp [g]; abel
    change regionTrace A x (x+g)-regionTrace B x (x+g)=0 at hz
    rw [hshift] at hz
    exact sub_eq_zero.mp hz

theorem compressed_pauli : compressedPauli := by
  classical
  intro X V instG instF instD instV c g s A hc hA
  let f : X → ℂ := fun x => s x * A x (x+g)
  let S : Finset X := Finset.univ.image c
  have he : (∑ x : X, f x)=∑ x ∈ S, f x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    have hn : x ∉ Set.range c := by
      rintro ⟨v,rfl⟩
      exact hx (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
    simp [f,hA x (x+g) hn]
  rw [show (∑ x : X, s x * A x (x+g))=∑ x : X, f x from rfl,he]
  exact Finset.sum_image (fun _ _ _ _ h => hc h)

theorem sync_vanishing : syncVanishing := by
  classical
  intro I instF instD V instV M cost a f hc hbudget hz
  have hex : ∃ i ∈ M, cost i=a := by
    by_contra hn
    have hi : ∀ i ∈ M, a+1 ≤ cost i := by
      intro i hi
      have hne : cost i ≠ a := fun h => hn ⟨i,hi,h⟩
      have hle := hc i
      omega
    have hsum : (∑ i, (a + (if i ∈ M then 1 else 0))) ≤ ∑ i, cost i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i ∈ M
      · simp [h,hi i h]
      · simp [h,hc i]
    have hcard : (∑ i : I, (a + (if i ∈ M then 1 else 0))) =
        a * Fintype.card I + M.card := by
      rw [Finset.sum_add_distrib]
      have he : (Finset.univ.filter (fun i : I => i ∈ M))=M := by ext i; simp
      rw [← Finset.sum_filter,he]
      simp [Nat.mul_comm]
    rw [hcard] at hsum
    omega
  obtain ⟨i,hi,he⟩ := hex
  intro t
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz t i hi he)

end BranchMagic
