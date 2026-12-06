# Base change of quasi-coherent sections on affine opens

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.MorphismSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Y → X`, let `ℱ` be a quasi-coherent `𝒪_X`-module, and take affine opens `U ⊆ X`, `V ⊆ Y` with `V ⊆ f⁻¹U`. Put `R = Γ(U, 𝒪_X)` and `C = Γ(V, 𝒪_Y)`. The theorem `isBaseChange_pullbackSection_of_isAffineOpen` identifies `Γ(V, f^*ℱ)` with `C ⊗_R Γ(U, ℱ)`. The supplied scalar structures must use the section map `f.appLE` and the supplied linear map must agree pointwise with pullback of sections. The proof uses the affine extension-of-scalars isomorphism sending `1 ⊗ a` to the pullback of a.

The theorem `isPushout_pullbackSections_of_isAffineOpen` uses commutative rings `A, B` linearly identified with the original and pulled-back section modules over `R, C`, respectively. With compatible scalar towers and with `A → B` corresponding to section pullback under these identifications, the square with horizontal maps `R → A`, `C → B` is a pushout. The proof transports the module base change through the linear equivalences and uses its normalization on pure tensors.

The module docstring also announces this pushout in `CommRingCat` and through `Spec`; these forms are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/MorphismSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isPullback_SpecMap_pullbackSections_of_isAffineOpen`, `AlgebraicGeometry.isPushout_commRingCat_pullbackSections_of_isAffineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
