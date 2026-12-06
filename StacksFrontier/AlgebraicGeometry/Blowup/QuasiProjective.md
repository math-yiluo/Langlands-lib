# H-quasi-projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Blowup.QuasiProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ S` of schemes, `AlgebraicGeometry.IsHQuasiProjective f` is the condition that there exist `n ∈ ℕ` and a quasi-compact immersion `i : X ⟶ ℙⁿ_S` (`projectiveSpaceOver n S`) whose composite with the structure morphism `ℙⁿ_S ⟶ S` is `f`. It is an abbreviation of `Stacks.HProjective.IsHQuasiProjective`. The immersion need not be closed, and the definition asks for a single immersion over `S`, not separate immersions over an open cover. The module docstring also announces local quasi-projectivity over an open cover of the base; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VW](https://stacks.math.columbia.edu/tag/01VW) | `IsHQuasiProjective` | H-quasi-projective |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/QuasiProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsLocallyQuasiProjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
