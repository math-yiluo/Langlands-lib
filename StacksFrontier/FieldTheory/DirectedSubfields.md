# Nonzero coordinate vectors over directed intersections

Module `StacksFrontier.FieldTheory.DirectedSubfields`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K/k be a field extension and let a nonempty downward-directed family of intermediate fields have intersection k. For a K-linear subspace V of Kⁿ, `intersection_subfields_07P3` states that V contains a nonzero vector with coordinates in k if and only if it contains such a vector with coordinates in each member of the family, separately. The proof uses induction on the number of coordinates, reducing via the subspace with zero last coordinate or normalizing the last coordinate to one. Downward directedness and the intersection hypothesis then let the coordinate constraints descend to k.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07P3](https://stacks.math.columbia.edu/tag/07P3) | `intersection_subfields_07P3` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 21.8.1 | `intersection_subfields_07P3` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/FieldTheory/DirectedSubfields.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `coordSubset_def`, `mem_coordSubset_iff`, `zero_mem_coordSubset`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
