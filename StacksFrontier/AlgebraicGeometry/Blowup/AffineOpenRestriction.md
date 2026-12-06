# Flat restriction between affine opens

Module `StacksFrontier.AlgebraicGeometry.Blowup.AffineOpenRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine opens `U ≤ V` of a scheme `S`, `isOpenImmersion_Spec_map_presheaf_map` shows that `Spec` of the restriction map `Γ(S, V) ⟶ Γ(S, U)` is an open immersion. The affine identifications match it with the inclusion `U ⟶ V` of open subschemes. Therefore `flat_presheaf_map_of_isAffineOpen` proves flatness of the restriction ring map since open immersions are flat and flatness of a ring map is detected on `Spec`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AffineOpenRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
