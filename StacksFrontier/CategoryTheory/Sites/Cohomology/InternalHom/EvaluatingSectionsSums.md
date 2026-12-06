# Evaluation of the zero internal Hom section

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluatingSectionsSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `applyHomSectionOver_zero_left` says that over any arrow V → U, evaluating the zero homogeneous internal Hom section on a local section of the source gives zero. The section-to-cochain equivalence preserves zero, and evaluation of its homogeneous component gives the formula.

The module docstring also announces that evaluation distributes over finite sums in either variable; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluatingSectionsSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.applyHomSectionOver_sum_left`, `AlgebraicGeometry.RingedSite.applyHomSectionOver_sum_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
