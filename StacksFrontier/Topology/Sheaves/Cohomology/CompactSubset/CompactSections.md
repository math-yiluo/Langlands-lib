# Sections that agree near every point of a subset

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CompactSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{v}`, F a sheaf on X with values in a concrete category C, and T ⊆ X any subset.

## Main results

- `exists_opens_restrict_eq_of_locallyEqOn`: let s ∈ F(U), t ∈ F(V). If every x ∈ T has an open neighbourhood N ⊆ U ∩ V with s|_N = t|_N, there is an open A ⊇ T with A ⊆ U ∩ V and s|_A = t|_A. C has limits of size v, preserved by its forgetful functor, which reflects isomorphisms. A is the union of the N; the locality axiom concludes.
- `exists_opens_restrict_eq_of_germ_eqOn`: the same conclusion when T ⊆ U ∩ V and the germs of s and t agree on T. It also needs colimits in C, filtered ones preserved by forgetting, and morphisms of C in universe v. Equal germs agree on a neighbourhood (`germ_eq`).
- `map_op_comp_apply`: restricting along W ⊇ V ⊇ U is restricting along W ⊇ U.

## Watch for

No compactness is used. The module docstring also announces gluing over quasi-compact subsets; the file lacks it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CompactSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Topology.exists_opens_germ_eq_of_isCompact`, `Stacks.Topology.exists_opens_germ_eq_of_isCompact_of_pairwiseSeparated`, `Stacks.Topology.exists_opens_glue_of_isCompact`, `Stacks.Topology.exists_opens_glue_of_isCompact_of_pairwiseSeparated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
