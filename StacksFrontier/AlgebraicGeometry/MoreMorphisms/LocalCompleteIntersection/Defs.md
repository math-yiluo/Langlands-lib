# Local complete intersection morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme morphism f : X → S satisfies `AlgebraicGeometry.KoszulAt f x` if it is of finite type at x and there is an open neighborhood U of x on which f factors as a Koszul-regular immersion U ↪ P followed by a smooth morphism P → S. `AlgebraicGeometry.IsLocalCompleteIntersectionMorphism` asks for this at every point of X. The definition uses a local factorization of scheme morphisms, not a chosen polynomial presentation of a ring map. The module docstring also lists, as results, the pointwise criterion and the finite-type consequence of being Koszul at a point; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [069F](https://stacks.math.columbia.edu/tag/069F) | `KoszulAt` | part (1): Koszul at a point |
| [069F](https://stacks.math.columbia.edu/tag/069F) | `IsLocalCompleteIntersectionMorphism` | part (2): local complete intersection morphism |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VIII 1.1 | `KoszulAt` | at a point |
| SGA | 6 VIII 1.1 | `IsLocalCompleteIntersectionMorphism` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsLocalCompleteIntersectionMorphism.koszulAt`, `AlgebraicGeometry.KoszulAt.finiteTypeAt`, `AlgebraicGeometry.isLocalCompleteIntersection_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
