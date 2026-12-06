# Composition of regular immersions

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isRegularImmersion_comp`: two composable regular immersions i : Z → Y and j : Y → X have regular composite (part (1) of Tag 067Q). A regular ideal sheaf of a closed immersion pulls back through an open immersion of the target (`isRegularIdealSheaf_of_isPullback_of_isOpenImmersion`), with defining ideals compared on affine sections by `ker_ideal_of_open_pullback`. `exists_open_isPullback_liftCoborder` restricts the closed factor of j to a closed immersion from the coborder open of i into an open W of X. This reduces the composition assertion to composition of regular closed immersions (`isRegularIdealSheaf_comp_of_isClosedImmersion`), read on W. The tagged declaration handles arbitrary immersions, not only already closed ones.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067Q](https://stacks.math.columbia.edu/tag/067Q) | `isRegularImmersion_comp` | composition_regular |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.1.5 | `isRegularImmersion_comp` |  |
| SGA | 6 VIII 1.1 | `isRegularImmersion_comp` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
