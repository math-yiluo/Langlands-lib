# A derived-limit test for the Mittag-Leffler condition

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.MittagLeffler`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct` (Emmanouil's criterion): for a tower of abelian groups indexed by ℕ, the Mittag-Leffler condition is equivalent to vanishing of the first right derived limit of both the tower and its countable coproduct of copies, for any supplied model of the right derived limit. The proof computes this group as the cokernel of the product difference map. Stable images imply surjectivity of that map, also for the pointwise finite-support direct sum. In the reverse direction only the surjectivity for that sum is used, and it forces the images to stabilize. Closure of the Mittag-Leffler condition under extensions of towers, `isMittagLeffler_of_shortExact` (Tag 0CQB), is proved in the imported module `StacksFrontier.Algebra.Homology.InverseLimit`, not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CQA](https://stacks.math.columbia.edu/tag/0CQA) | `isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct` |  |
| [0CQB](https://stacks.math.columbia.edu/tag/0CQB) | `isMittagLeffler_of_shortExact` | In a short exact sequence of inverse systems of abelian groups indexed by the natural numbers, if the outer two systems are Mittag-Leffler, then the middle system is Mittag-Leffler. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/MittagLeffler.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `Rlim.finsuppDiagram_map_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
