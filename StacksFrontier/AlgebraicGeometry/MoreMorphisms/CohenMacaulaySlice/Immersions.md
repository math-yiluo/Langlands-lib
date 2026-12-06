# Restriction and base change of regular slices

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.Immersions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf `I` on `X` and a morphism `j : Y ⟶ X`, the closed subscheme of the pulled-back ideal sheaf `I.comap j` is the base change of the closed subscheme of `I` (`isPullback_subschemeι_comap`). For `j` an open immersion, `isRegularImmersion_comap_of_isOpenImmersion` shows that regularity of the immersion is preserved, and `flat_comap_of_isOpenImmersion` that flatness of the closed subscheme over a base `S` is preserved. `isRegularImmersion_pullback_snd_of_isRelativeQuasiRegular`: for a flat morphism `f : X ⟶ S` locally of finite presentation, the base change along any `g : S' ⟶ S` of a relative quasi-regular immersion `i` is a regular immersion into the pulled-back ambient scheme. Both regularity statements apply `isRegularImmersion_of_isPullback_of_flat` (Tag 067P) to a cartesian square; the last transports Tag 063U along the pullback symmetry.

The file also records, in `germ_comp_of_lift` and `germ_comp_of_lift_of_eq`, compatibility of representing a germ by a global section with composition: after pulling back again, the image of the given germ is the germ of the pulled-back section.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/Immersions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
