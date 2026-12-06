# Finite generation on affine subopens

Module `StacksFrontier.AlgebraicGeometry.Affine.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be quasi-coherent on X. If F has finitely many generating sections on some neighbourhood of each point of W, `finite_sections_le` proves that `Γ(F, U)` is a finite `Γ(X, U)`-module for every affine open U ≤ W. Finite generation can be tested on basic opens of U whose defining functions generate the unit ideal.

If W is quasi-compact inside an affine open V, and `Γ(F, Z)` is finite over `Γ(X, Z)` for every affine open Z ≤ W, `exists_finite_spanning_subset` gives one finite set of sections over V whose restrictions generate `Γ(F, Z)` for every such Z. Choose finitely many basic opens of V covering W, lift their generators up to localization, then use the finite union of these lifts. The lemma `span_restrict_eq_top_of_le` transports generation along further affine restrictions, and the private lemma `mem_span_restrict_of_forall_basicOpen` checks membership in a span on basic opens of Z cutting out a unit ideal, which gives generation over an arbitrary affine Z ≤ W. `image_res_res` and `restrictₗ_apply` are the bookkeeping lemmas for iterated restriction. The sections need not generate on all of V.

The module docstring also announces a result that membership in such a span is local on an affine open; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Affine/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01PFAffine.mem_span_restrict_of_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
