# Twisting sheaves on Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜 : ℕ → σ` be a grading of a commutative ring `S` by additive subgroups. `homogeneousSubmodule` reads `𝒜 i` as a `ℤ`-submodule of `S`, and `integerGrading` extends the grading by zero to negative degrees (`integerGrading_natCast`, `integerGrading_neg`). `twistGrading 𝒜 n` is the grading `i ↦ S_{i+n}` of `S(n)` for an integer `n`; the underlying module stays `S`. For `[GradedRing 𝒜]`, the instances `integerGradingDecomposition` and `twistGradingDecomposition` obtain both decompositions from internal direct sums, by adding zero pieces and then translating the index set by `n`. `twistGradingGradedSMul` makes `S(n)` a graded `S`-module, using homogeneous multiplication, or the zero piece in a negative degree.

`twistingSheaf 𝒜 n` defines `𝒪_{Proj S}(n)` as the library's associated-module sheaf of `S(n)`, with the ring and the sheaf in one universe `u`. The file proves no property of the twist, such as invertibility, and does not define the twist of an arbitrary module sheaf, which the module docstring announces.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MN](https://stacks.math.columbia.edu/tag/01MN) | `twistingSheaf` | part (1), twist of the structure sheaf |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VI 1.2 | `twistGrading` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_natCast`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_zero`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
