# Very ampleness of the first exceptional twist

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistVeryAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring A, the result `isRelativelyVeryAmple_curveTwistSheaf_one` proves very ampleness of `𝒪_E(1)` for `E ⟶ Spec κ`, `κ` the residue field. The blowup immerses into a projective space over `Spec A`, carrying the hyperplane sheaf to `𝒪_X(1)`; composing with the closed immersion `E ⟶ X` gives an immersion of `E` carrying the hyperplane sheaf to `𝒪_E(1)`, whose composite to `Spec A` factors through the closed point, and this is read as relative very ampleness over `Spec κ`. No rational-singularity condition on A is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B63](https://stacks.math.columbia.edu/tag/0B63) | `isRelativelyVeryAmple_curveTwistSheaf_one` | clause (2): the first twist on the exceptional curve is very ample over the residue field |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistVeryAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
