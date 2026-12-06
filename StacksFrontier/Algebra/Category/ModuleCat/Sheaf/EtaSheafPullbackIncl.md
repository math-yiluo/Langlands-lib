# The pullback of a morphism to the structure sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EtaSheafPullbackIncl`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of ringed spaces and a morphism `ι : I ⟶ 𝒪_Y` of sheaves of modules, `Stacks.IdealTorsion.Eta.pullbackIdealIncl` is the composite `f^*I →[f^*ι] f^*𝒪_Y ≃ 𝒪_X`. For an open `U ⊆ Y` and `a ∈ I(U)`, `idealSection_pullbackIdealIncl` says that this composite sends the pullback-unit image of a over `f⁻¹U` to `f^♯(ι(a))`. The proof uses naturality of the pullback unit and the formula on local sections for the pullback of the structure sheaf. Neither invertibility of I nor injectivity of `ι` is assumed; the construction does not assert that the pulled-back map is an inclusion.

The compatibility of the comparison of Tag 01CD with the ideal inclusion, which the module docstring announces as the main result, and the formula for the degree-zero ideal inclusion on pure tensors are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafPullbackIncl.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.IdealTorsion.Eta.comparisonBifunctorIso_app_hom_comp_idealPowerIncl_zero`, `Stacks.IdealTorsion.Eta.idealPowerIncl_zero_tmul`, `Stacks.IdealTorsion.Eta.map_idealPowerIncl_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
