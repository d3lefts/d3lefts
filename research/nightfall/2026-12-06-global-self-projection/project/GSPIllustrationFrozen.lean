import GSPDigitalRealization
import GSPStaticCode
import GSPTensorMarginal

open scoped BigOperators
noncomputable section

namespace Nightfall.GSP.Digital
def Frozen_finite_truth_table : Prop :=
  ∀ {n : ℕ} (f : (Fin n→Bool)→Bool),
    ∃ c : Circuit n,∀ x,eval x c=f x

def Frozen_binary_register_minimum : Prop :=
  ∀ (S : Type) [Fintype S] (n : ℕ),
    (∃ e : S→Fin n→Bool,Function.Injective e) ↔
      Nat.clog 2 (Fintype.card S)≤n

def Frozen_finite_digital_map : Prop :=
  ∀ (S T : Type) [Fintype S] [Fintype T] [Nonempty T]
    (f : S→T),
    ∃ (e : S→Fin (Nat.clog 2 (Fintype.card S))→Bool)
      (d : T→Fin (Nat.clog 2 (Fintype.card T))→Bool)
      (c : Fin (Nat.clog 2 (Fintype.card T))→Circuit (Nat.clog 2 (Fintype.card S))),
      Function.Injective e ∧ Function.Injective d ∧
        ∀ s j,eval (e s) (c j)=d (f s) j

def Frozen_controller_register_cost : Prop :=
  ∀ {I : Type} [Fintype I] (G : I→Type)
    [∀ i,Fintype (G i)] (b : I→ℕ),
    (∃ e : (i : I)→G i→Fin (b i)→Bool,∀ i,Function.Injective (e i)) ↔
    ∀ i,Nat.clog 2 (Fintype.card (G i))≤b i

end Nightfall.GSP.Digital

namespace Nightfall.GSP.StaticCode
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
def Frozen_code_wyner_dimension : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (C : Submodule F (I→F)) [Fintype C]
    (hC : MinimumDistance C 2),
    wyner (X:=fun _ : I=>F) (codeMass C)/Real.log 2=Module.finrank F C

def Frozen_short_projection_surjective : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (C : Submodule F (I→F))
    (d : ℕ) (hd : DualDistance C d) {J : Type} [Fintype J]
    (q : J→I) (hq : Function.Injective q) (ht : Fintype.card J<d),
    Function.Surjective ((select q).comp C.subtype)

def Frozen_short_projection_uniform : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (C : Submodule F (I→F)) [Fintype C]
    (d : ℕ) (hd : DualDistance C d) {J : Type} [Fintype J] [DecidableEq J]
    (q : J→I) (hq : Function.Injective q) (ht : Fintype.card J<d),
    sliceMass ((select q).comp C.subtype) (uniform C)=uniform (J→F)

def Frozen_adaptive_short_transcripts : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (C : Submodule F (I→F)) [Fintype C]
    (d t : ℕ) (hd : DualDistance C d) (ht : t<d)
    (q : Fin t→(Fin t→F)→I)
    (causal : ∀ j a b,(∀ k : Fin t,k.val<j.val → a k=b k) → q j a=q j b)
    (distinct : ∀ a,Function.Injective (fun j=>q j a))
    (trace : C→Fin t→F)
    (actual : ∀ x j,trace x j=x.val (q j (trace x))),
    sliceMass trace (uniform C)=uniform (Fin t→F)

end Nightfall.GSP.StaticCode

namespace Nightfall.GSP.TensorMarginal
def Frozen_tensor_distance_lower : Prop :=
  ∀ n (x : Site n→F),InCode n x→x≠0→2^n≤weight n x

def Frozen_tensor_partial_trace_equal : Prop :=
  ∀ (n : ℕ) (S : Finset (Site n))
    (hS : S.card<2^n) (p : ℂ) (a a' : S→F),
    (∑ b : {i : Site n // i∉S}→F,coherent p (merge S a b) (merge S a' b))=
    ∑ b : {i : Site n // i∉S}→F,dephased p (merge S a b) (merge S a' b)

end Nightfall.GSP.TensorMarginal
end
