import GSPIllustrationFrozen
import GSPFinalLiftFrozen
import GSPUnifiedSupplementStatements
import GSPFinalBoundaryStatements
import GSPCompletionStatements
import GSPFinalClauseStatements
import GSPQuantumRACFrozen
import GSPClauseSupplementStatements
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

-- additional printed-clause supplement SHA-256 027d0931234f47f563c75ee662683e1295414f0b4c99f1244e17e1554a21bd73
-- supplemental source GSPQuantumAttainmentStatements.lean SHA-256 9582050c5a604a54b68c4357061fca027e11ed9643445db96d685343aee7bbd7
-- supplemental source GSPQuantumAttainment.lean SHA-256 c3714149d52146b30a119bbdb489abf22667869cd79e737f01ed99cc733c5a7a
-- supplemental source GSPRingExample.lean SHA-256 53e3556c067fe08e0fb70d4bee52af99e989fc81252bbc79be472692734a5b33
-- supplemental source GSPExactExampleCompletion.lean SHA-256 cdcc5cfc5e6a4774aaf5933c12ae0df703f3e4629ecdad75e7812f45cdd309b2
-- supplemental source GSPAccessOperational.lean SHA-256 d0f0d63ed9d063c1957cd58975681639b1421611ae03c97643c797caf8c5aa05
-- supplemental source GSPLinearClauseCompletion.lean SHA-256 783514866b538e46f32098b9069e57d7759f77c56c3252c29c86b649ab4a0984
-- supplemental source GSPInstrumentStatements.lean SHA-256 408bda15866d2298f1a4b6072de361320123357e61cd09bcb90c10513b5c9661
-- supplemental source GSPInstrumentEndpoints.lean SHA-256 49e71fe5b80598a44a0e081f2579866ee0f8d926bc32fa2d35736eb178677ac6

-- quantum RAC frozen statement SHA-256 40433a813e859cb92ff6741452a22f8fcb1c21fb8be7233900e2729ea820101e

-- Supplemental propositions SHA-256: f7b2bc07113a2abc89d84cc68e98c668e05f27bf4bbbb138ca678389ea5ca983
-- GSPArbitraryPriorSplit SHA-256: 54476e6af7c3080d1bfd13a39d71bd99ff34d750f1147da41e0a40b16da9f83b
-- GSPHammingAttainment SHA-256: ce1179ed267b963b32feb00d32ef0ab13e61c0d20dbef96b16d2817f1e9f600c
-- GSPBasisExperiments SHA-256: dd65ad2194724db890443f5533eeb9c3d062cd49c8d3030ea5c409f5e4119bbc
-- GSPQuantumOperational SHA-256: 959d914b3b5b31f590f4c85d40e3086d0a907f33ddd79f8e83153df94761d619
-- GSPInterfaceMinima SHA-256: ba3a71623002de517040cbbfa777539146681717f4fa2c203d01b3f10c9bb88a

-- completion statement bytes: 737eafc7f3ebf1d9818c4b1fc683b950d046886be507102ce858dc4767e3067a

-- Final boundary proposition bytes: 8dd8488f1e37413432fe4897bf1c8393eb57a72f8d50c03997d6b2f0ffeab2b9

-- Unified supplementary proposition bytes: 97a3241aff18316dfbb5fcc26eaa6a616b216fead54daad9c9fe596078c8e1ca
-- GSPIsolationWitness SHA-256: f301d718595a8a791b4397151c480289491d593a5e3b2a78a73ccc928f0e7062
-- GSPInformationLedger SHA-256: d89f3dbe11d5fe0426f0477531de9ba6b693df02b9922d69f2230d1c1e1c807a
-- GSPClassicalProductInit SHA-256: f255e860b34454a286c52c6d0f6a1aa6e2fd014fa6d174b1ab5aa3d5741c191e

-- Lift proposition bytes: 2b9c35881cabb0ba999498e666586b7a0f5efee5b50792dbbca88dd5fcd4e7c7
-- Lift proof bytes: 8edd3a209c2231f4e993cb78f43bca0259aad04d77d53955dd8738fbfd4301e8

-- Illustration and digital implementation propositions: 89d81d2befdcfed21b35ab2949655348459ef99be6e6517ac58700fdb4532cef
-- GSPDigitalRealization SHA-256: 2e41488c5dc7554163b8f8b87f5336f44741816095ccc8499c45395c04033471
-- GSPStaticCode SHA-256: b046fa961e6121de0a5e3d25eee7eae060c5f6d4222c35737e5dbffaec2ad7d5
-- GSPTensorMarginal SHA-256: 0aaeae18556882cf99dd03113c30684dc2c38d4aad9f368281b71bcda46884fe
