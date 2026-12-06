# Scalar multiples of the unit in degree zero

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a graded algebra of sheaves of modules over a ring sheaf `R`, with the same ring and module section universe. If an isomorphism `e : A.piece 0 ≅ SheafOfModules.unit R` onto the free rank-one module sheaf sends the algebra unit to `1` on every object, then `SheafOfModules.GradedAlgebra.bijective_smul_one_of_pieceZeroIsoUnit` says that `r ↦ r • 1_A`, from `R(U)` to the sections of `A₀` over `U`, is bijective for each object `U`. Under `e`, a scalar multiple `r • 1_A` becomes `r`, which gives injectivity; surjectivity is the imported lemma `SheafOfModules.GradedAlgebra.exists_smul_one_of_isoUnit`, which takes `r = e(x)`. The module docstring also discusses constructing the requisite isomorphism for symmetric algebras, which is not done here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/DegreeZero/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.bijective_smul_one_symmetricAlgebra`, `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraPieceZeroIso`, `PresheafOfModules.bijective_smul_one_symmetricAlgebraSheafify`, `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso`, `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso_hom_one`, `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso_inv`, `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso_inv_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
