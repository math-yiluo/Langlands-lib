# Open immersions of open subschemes are regular

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.OpenImmersionRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.isRegularImmersion_ι`: the inclusion `U.ι` of an open subscheme `U` of a scheme `X` is a regular immersion. Regularity of an immersion may be tested on an open through which it factors as a closed immersion (`isRegularImmersion_iff_of_open`); `U.ι` factors through `U` as the identity, whose defining ideal is zero and so is generated on every affine open by the empty family, an empty regular sequence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/OpenImmersionRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
