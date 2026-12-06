# Relative projective space from the integral model

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The scheme `projectiveSpaceAtUniverse n` is `Proj` of the polynomial ring in `n + 1` variables over `ULift.{u} ℤ`, the copy of the integers in the universe `u` of the base, with the grading by total degree. `projectiveSpaceOver n S` is its base change to a scheme `S` in universe `u`, the pullback over the terminal scheme. The instance `projectiveSpaceOver.over` makes it canonically over `S` by the first projection, and `projectiveSpaceOver.toIntegralAtUniverse` is the second projection. `projectiveSpaceOverRing n R` is `projectiveSpaceOver n (Spec R)`. The file only makes these definitions; the comparison with `Proj ℤ[T₀, …, Tₙ]` at universe zero, which the module docstring describes, is not in it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NF](https://stacks.math.columbia.edu/tag/01NF) | `projectiveSpaceOver` | projective space over a scheme |
| [01NF](https://stacks.math.columbia.edu/tag/01NF) | `projectiveSpaceOverRing` | projective space over a ring |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.projectiveSpace`, `AlgebraicGeometry.projectiveSpaceIntegralIso`, `AlgebraicGeometry.projectiveSpaceOver.lift`, `AlgebraicGeometry.projectiveSpaceOver.lift_fst`, `AlgebraicGeometry.projectiveSpaceOver.lift_toIntegral`, `AlgebraicGeometry.projectiveSpaceOver.toIntegral`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
