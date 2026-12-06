# Preservation of higher direct image vanishing under base change

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.BaseChangeVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a top-degree base-change situation, if the original map has zero higher direct images of every quasi-coherent sheaf in degrees above d, its base change has the same vanishing: this is `isZero_rightDerivedPlus_pushforward_baseChange`, conclusion (a) of Tag 0EX3. There is no flatness assumption on the base change.

For affine bases the upper horizontal map is affine. `isZero_rightDerivedPlus_pushforward_baseChange_of_isAffine` treats that case in one degree and for one module: one applies the assumed vanishing to the affine pushforward of the new quasi-coherent sheaf and compares cohomology. Over an affine base, vanishing of a higher direct image gives vanishing of cohomology (`isZero_cohomology_of_isZero_rightDerivedPlus_pushforward`, by Tag 01XK); along an affine morphism, vanishing of the cohomology of the direct image gives that of the cohomology upstairs (`isZero_cohomology_of_isZero_cohomology_pushforward_of_isAffineHom`, by Tag 089W); and cohomology vanishing detects vanishing of the higher direct image over the new affine base. The reduction `isZero_rightDerivedPlus_pushforward_of_affineCase` then gives the general case. Only the vanishing clause is proved here, not a top-degree base-change isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0EX3](https://stacks.math.columbia.edu/tag/0EX3) | `isZero_rightDerivedPlus_pushforward_baseChange` | (a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/BaseChangeVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
