# Separatedness from affine nonvanishing opens

Module `StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.Separated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible on X. Suppose every point lies in an affine nonvanishing open of a global section of a positive tensor power of L. Then `quasiSeparatedSpace_of_exists_affine_nonvanishingOpen` gives quasi-separatedness, using affineness of intersections, and `isSeparated_of_exists_affine_nonvanishingOpen` gives separatedness. For the valuative uniqueness test, choose sections nonvanishing at the two images of the closed point and pass to powers of the same degree. The two ratios of these sections are reciprocal on the intersection of their nonvanishing opens; since global sections of Spec R inject into the fraction field, the pulled-back ratios are reciprocal in the valuation ring as well, so the second map also lands in the first affine open. Equality there follows from equality over the fraction field. The theorem `Scheme.Modules.StacksIsAmple.isSeparated` applies the criterion to an ample invertible module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PY](https://stacks.math.columbia.edu/tag/01PY) | `isSeparated_of_exists_affine_nonvanishingOpen` |  |
| [09MP](https://stacks.math.columbia.edu/tag/09MP) | `Scheme.Modules.StacksIsAmple.isSeparated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/Separated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.IsAmple.isSeparated` is `AlgebraicGeometry.Scheme.Modules.StacksIsAmple.isSeparated` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
