# Resolution of an integral Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsResolution f` is the predicate of Tag 0BGK: for a morphism `f : X ⟶ Y` to a scheme `Y` that is integral and Noetherian (typeclass assumptions), it says that `f` is a modification (`IsModification f`) and that `X` is regular in the library's sense `StacksIsRegular`. It is an abbreviation for this conjunction. The lemmas `IsResolution.isModification` and `IsResolution.source_isRegular` are its two projections. The file constructs no resolution, and the characterization lemma that its module docstring announces is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGK](https://stacks.math.columbia.edu/tag/0BGK) | `IsResolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isResolution_iff`, `AlgebraicGeometry.isResolution_of`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
