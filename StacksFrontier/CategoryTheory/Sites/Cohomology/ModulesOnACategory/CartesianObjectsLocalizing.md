# Direct sums of cartesian derived modules

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjectsLocalizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For supplied base-change data, the condition that all derived section comparisons are invertible is invariant under isomorphisms (`isQC_isClosedUnderIsomorphisms`) and closed under direct sums indexed by an arbitrary type (`isQC_isClosedUnderColimitsOfShape`). The direct-sum proof discards zero summands and uses local smallness to shrink the support of nonzero summands. On the resulting small discrete diagram, derived evaluations preserve coproducts, and base change preserves them as a left adjoint. The comparison is invertible on the colimit when it is invertible on the summands. The module docstring also announces that `QC(O)` is saturated and triangulated; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYW](https://stacks.math.columbia.edu/tag/0GYW) | `isQC_isClosedUnderIsomorphisms` | strictly full |
| [0GYW](https://stacks.math.columbia.edu/tag/0GYW) | `isQC_isClosedUnderColimitsOfShape` | arbitrary direct sums |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianObjectsLocalizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
