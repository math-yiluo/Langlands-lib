# Top-degree vanishing above the dualizing twist

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space of positive dimension over any scheme, `isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt` proves that the n-th higher direct image of 𝒪(d) vanishes for d>−n−1. It applies a vanishing computation on polynomial projective space over a ring and transfers it to affine opens of the base. This is the vanishing range of the top row, not a formula for its other twists.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VI 2.8 | `isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/TopDegreeVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
