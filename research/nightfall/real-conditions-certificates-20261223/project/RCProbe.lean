import Mathlib
open CategoryTheory
#check @CategoryTheory.ProjectiveResolution.leftDerived_app_eq
#check @CategoryTheory.ProjectiveResolution.fromLeftDerivedZero'
#check @CategoryTheory.ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'
#check @CategoryTheory.instIsIsoFromLeftDerivedZero'
#check @CategoryTheory.Tor_map
#check @CategoryTheory.Tor_obj
#print CategoryTheory.Tor
#check @HomologicalComplex.shortExact_of_degreewise_shortExact
#check @ShortComplex.ShortExact.homology_exact₃
#check @ShortComplex.ShortExact.homology_exact₁
#check @ShortComplex.ShortExact.δ
#check @HomologicalComplex.homologyι_naturality
#check @HomologicalComplex.isIso_homologyι
#check @ChainComplex.isIso_homologyι₀
#check @HomologicalComplex.p_opcyclesMap
#check @ShortComplex.moduleCat_exact_iff_function_exact
#check @ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
#check @ModuleCat.MonoidalCategory.whiskerRight_def
#check @ModuleCat.mono_iff_injective
#check @ModuleCat.epi_iff_surjective
#check @IsProjective.iff_projective
#check @ModuleCat.projective_of_categoryTheory_projective
#check @Module.Flat.rTensor_preserves_injective_linearMap
#check @rTensor_exact
#check @NatTrans.mapHomologicalComplex
#check @ProjectiveResolution.isoLeftDerivedObj
#synth HasProjectiveResolutions (ModuleCat.{0} ℤ)
#synth MonoidalPreadditive (ModuleCat.{0} ℤ)
#synth Limits.PreservesFiniteColimits ((MonoidalCategory.tensoringLeft (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))
#check @Matrix.posSemidef_iff_eq_conjTranspose_mul_self
open Matrix in
example {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : A.PosSemidef) : ∃ B : Matrix n n ℂ, A = Bᴴ * B := by exact?
