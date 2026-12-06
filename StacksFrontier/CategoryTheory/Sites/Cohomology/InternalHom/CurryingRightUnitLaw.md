# The right tensor unit law for internal-Hom currying

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingRightUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

With the structure sheaf `O` in degree zero (`structureSheafComplex X`), `homMap_structureSheafHomIso_inv_comp_sheafHomTensorCurryIso'` identifies two maps from `SheafHom(A, M)` to `SheafHom(Tot(A ⊗_O O[0]), M)`: replace `M` by `SheafHom(O[0], M)` through `structureSheafHomIso X M` and curry with `sheafHomTensorCurryIso`, or precompose with the right unit isomorphism `structureSheafComplexTensorRightIso X A`. The file assumes sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes.

`curryFun_homMap_structureSheafHomIso_inv` verifies the comparison on local homogeneous tensors. In degree zero the unit factor is a scalar times `1`; linearity reduces to `a ⊗ 1`, where the unitor and evaluation formulas give equality. In other degrees the unit factor vanishes.

The module docstring also announces the same identity with the collapse written `ρ_ A`; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingRightUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homMap_structureSheafHomIso_inv_comp_sheafHomTensorCurryIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
