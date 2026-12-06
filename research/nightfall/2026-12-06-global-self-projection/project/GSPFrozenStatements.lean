import GSPAdditionalFrozenStatements
import GSPManuscriptScalarStatements
import GSPManuscriptExampleStatements
import GSPManuscriptStatementsB
import GSPManuscriptStatementsC
import GSPManuscriptControlledStatements
import GSPManuscriptStatementsD
import GSPManuscriptQuantumStatements

namespace Nightfall.GSP.Manuscript
open scoped InnerProductSpace BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Quantum

/-- Candidate aggregate proposition map. Source identities are the
actual frozen statement module hashes and dependency closure in the
receipt. Not an authoritative full-manuscript coverage inventory. -/
def QuantumStrong64Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X H R P W : I → Type} {J O E Q : Type}
    [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)]
    [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)]
    [∀ i,FiniteDimensional ℂ (H i)]
    [∀ i,NormedAddCommGroup (R i)] [∀ i,InnerProductSpace ℂ (R i)]
    [∀ i,Fintype (P i)] [∀ i,Fintype (W i)]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
    [NormedAddCommGroup O] [InnerProductSpace ℂ O] [FiniteDimensional ℂ O]
    [Fintype E] [Fintype Q] {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : KrausFamily J O E) (step : A → KrausFamily J J E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)],
    StrongCommonChannel64 C M off T v rest prep read step recvec

def QuantumWeak65Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X H R P W : I → Type} {J O E Q : Type}
    [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,FiniteDimensional K (X i)]
    [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)]
    [∀ i,FiniteDimensional ℂ (H i)]
    [∀ i,NormedAddCommGroup (R i)] [∀ i,InnerProductSpace ℂ (R i)]
    [∀ i,Fintype (P i)] [∀ i,Fintype (W i)]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [FiniteDimensional ℂ J]
    [NormedAddCommGroup O] [InnerProductSpace ℂ O] [FiniteDimensional ℂ O]
    [Fintype E] [Fintype Q] {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X)
    (T : ∀ i,ProductPreparation (H i) (R i) J)
    (v : ∀ i,X i → P i → H i)
    (rest : ∀ i,Plant X → W i → R i)
    (prep : Plant X → Q → J)
    (read : List A → KrausFamily J O E)
    (recvec : ((i : I) → (C i →ₗ[K] K)) → O)
    [∀ i,Fintype (localRows C M i →ₗ[K] K)],
    WeakCommonChannel65 C M off T v rest prep read recvec

end Nightfall.GSP.Manuscript

-- frozen component GSPManuscriptStatementsB: 47f5592058e5d359c9a404f80a3de966b484358cde049f7d38038b0144660bec
-- frozen component GSPManuscriptStatementsC: ddb46a7f786b1fe2273fc24edaf2eabefccc1ae16aaf73f9184a94686cd2eef8
-- frozen component GSPManuscriptControlledStatements: 385019ca408d912e24ddf8d8cbe971edbe335802bea0b953ed4b4cb7d5671857
-- frozen component GSPManuscriptStatementsD: ba7b482886ab046b605020fe172f8ea3ed29cf076b5878d1df9ac9842a249e87

-- frozen additional literal propositions: 2b649094475acf287342dd3904b28a0b56f6ab9e6436a1657c27fc95064f448d
