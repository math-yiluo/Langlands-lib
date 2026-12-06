# Reindexing a Čech complex along a bijection

Module `StacksFrontier.CategoryTheory.CechReindex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U : ι → C be a family in a category with finite products, P a presheaf on C with values in a preadditive category with products, and e : ι' ≃ ι an equivalence of index types. `cechIso` is an isomorphism from the Čech complex of U with coefficients in P to that of the reindexed family i ↦ U (e i), even when ι and ι' lie in different universes. In each degree the factors are indexed by tuples of the family indices. `fwd` projects onto the factor at the reindexed tuple a ↦ e (x a), and `bwd` does the same with e⁻¹, followed by a transport along the equality of tuples. The defining equations on product projections show that they are inverse.

Deleting a tuple coordinate commutes with reindexing, so the forward maps preserve the alternating Čech differential (`fwd_comm`). This gives the complex isomorphism, and `isZero_homology_of_reindex` transports vanishing of homology in any degree from U to the reindexed family. The module docstring also lists a lemma on reindexing intersections; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/CechReindex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CategoryTheory.CechReindex.inter_reindex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
