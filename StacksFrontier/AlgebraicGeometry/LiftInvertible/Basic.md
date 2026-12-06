# Disjoint gluing and triviality of invertible modules on discrete schemes

Module `StacksFrontier.AlgebraicGeometry.LiftInvertible.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules L on a ringed space X, `exists_sections_eval_eq_of_pairwise_disjoint` glues any family of sections, one over each member of a pairwise disjoint open cover U, into a global section restricting to each of them. No compatibility hypothesis is needed: distinct members meet in the empty open, where a sheaf has at most one section.

For a scheme Z whose underlying space is discrete, `nonempty_iso_unit_of_discreteTopology` shows that every invertible module M (class `IsInvertible`) is isomorphic to the structure sheaf, so the Picard group of Z vanishes. Each point is open; clause 2 of Tag 0B8M gives on a neighbourhood of each point a section whose multiplication maps are bijective, these are restricted to the singleton opens and glued by the previous result, and the trivialization criterion `nonempty_iso_unit_of_bijective_smul_on_cover` applies. No finiteness of the set of points is needed.

The lifting results for invertible modules across a closed immersion into a Noetherian scheme of dimension at most one (special cases of Tag 09NY), announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LiftInvertible/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.LiftInvertible.discreteTopology_compl_of_topologicalKrullDim_le_one`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_discreteTopology`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_isIso_restrict`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_isIso_restrict_of_dimension_le_one`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_nonempty_iso_unit`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_not_irreducibleComponent_subset_range`, `Stacks.LiftInvertible.exists_modulePullback_iso_of_topologicalKrullDim_le_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
