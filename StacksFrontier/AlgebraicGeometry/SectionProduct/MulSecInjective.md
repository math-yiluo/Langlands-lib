# Unit comparison for multiplication by a section

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` and an invertible module `M` (`Stacks.Ample.IsInvertibleModule X M`), `isInvertible_stacks` transfers invertibility to `Stacks.SheafOfModules.IsInvertible` by rebuilding the tensor-functor data, and `exists_tensorSheaf_iso_unit` obtains a module `N` with a sheaf-tensor isomorphism `M ⊗ N ≅ 𝒪_X`.

For arbitrary `M`, `app_monoidalUnitSection_ofUnitHom` evaluates the morphism `ofUnitHom (M.unitHomEquiv.symm s) : 𝟙_ X.Modules ⟶ M` corresponding to a global section `s`: the canonical unit section `monoidalUnitSection X U` is sent to `s|_U`. The right triangle identity of sheafification at the free rank-one sheaf (`toSheafify_comp_unitIso_hom_val`) sends the canonical unit section to `1`. Substituting in the multiplication formula gives `mulSec_ofUnitHom_eq_tensorSection`: for `m ∈ Γ(F, U)` the product `mulSec` is `tensorSection F M m (s|_U)`, the image of `m ⊗ s|_U`. The module docstring announces that this multiplication is injective on sections over opens inside the nonvanishing locus; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/MulSecInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SectionProduct.eq_zero_of_germ_eq_zero`, `Stacks.SectionProduct.eq_zero_of_tensorSection_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
