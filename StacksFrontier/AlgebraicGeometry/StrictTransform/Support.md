# The support of the strict-transform ideal

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.Support`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, `b : S' ⟶ S` and an ideal sheaf `E` on `S'`, assume that the inclusion of the open complement of the inverse image of `Supp E` in `X ×_S S'` is quasi-compact. `Stacks.StrictTransform.support_ideal` identifies the support of the ideal defining the strict transform with the closure of that open in `X ×_S S'`. The proof: the defining ideal is the kernel of the inclusion of the open (`ideal_eq_ker_ι`), and the support of the kernel of a quasi-compact morphism is the closure of its range. `mem_support_ideal_of_notMem_exceptionalPreimage` deduces that each point of the open lies in this support.

The module docstring also lists the inclusion of this support in the closure as a separate result; it is not in the file, though it is one half of `support_ideal`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/Support.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StrictTransform.support_ideal_subset_closure_compl_exceptionalPreimage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
