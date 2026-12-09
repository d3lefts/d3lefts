Source: cslib-community/cslib-frontier, immutable commit 3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c. Apache 2.0; original author headers preserved. The port renames internal imports and replaces the Cslib initialization import with Mathlib to test compatibility on the frozen NIGHTFALL pin. No compiler, mathlib, or manuscript changes. This scoped replay checks the Gaussian angular identity only, not the universal quadratic converse.

- `GEImportedGaussianSheppard` ← `CslibFrontier.Foundations.Probability.Gaussian.Sheppard`
- `GEImportedUnorientedAngle` ← `CslibFrontier.Foundations.Geometry.Euclidean.Angle.Unoriented.Basic`
- `GEImportedBorelOrder` ← `CslibFrontier.Foundations.MeasureTheory.Constructions.BorelSpace.Order`
- `GEImportedGaussianMultivariate` ← `CslibFrontier.Foundations.Probability.Gaussian.Multivariate`
- `GEImportedGaussianReal` ← `CslibFrontier.Foundations.Probability.Gaussian.Real`
- `GEImportedArccos` ← `CslibFrontier.Foundations.Analysis.SpecialFunctions.Arccos`
- `Mathlib` ← `CslibFrontier.Init`
