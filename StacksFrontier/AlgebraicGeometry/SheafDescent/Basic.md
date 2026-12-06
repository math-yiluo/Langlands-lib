# Tensor inverses from rank-one local trivializations

Module `StacksFrontier.AlgebraicGeometry.SheafDescent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of modules `P` on a site `(C, J)` with a presheaf of commutative rings `O`, a `DualSection` over `U` gives a compatible `O(W)`-linear form on `P(W)` for every `W ⟶ U`. Reindexing defines `dual`; `ev : P ⊗ dual P ⟶ O` evaluates a form at the identity of the current object. A `Trivialization` over `U` identifies `P(W)` with `O(W)` compatibly for all `W ⟶ U`. `Trivialization.dualSection_spec` computes a dual section by its value on the local basis and `Trivialization.evAppEquiv` proves evaluation is a linear equivalence there.

Given trivializations on a family of objects covering the terminal object (`J.CoversTop`), evaluation is locally injective and locally surjective. With `O` a sheaf, weak sheafification of abelian presheaves and `WEqualsLocallyBijective`, `isIso_sheafify_map_ev` inverts it. `tensorFunComp` identifies successive sheafified left tensors with left tensoring by their sheafified product: tensoring preserves the maps inverted by sheafification, and associativity identifies the underlying tensor functors. `tensorDualUnitIso` identifies the sheafified tensor with the dual with the free rank-one sheaf.

`isInvertible_of_trivialization` uses this construction and symmetry to make tensoring with the sheafified dual an inverse functor to tensoring with the given sheaf. `isInvertible_of_isFiniteLocallyFreeOfRank_one` obtains these trivializations from local rank-one isomorphisms on slices, requiring the sheafification hypotheses on those slices as well.

The module docstring also lists invertibility of a sheaf of modules satisfying the library's local-triviality predicate as a main result; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafDescent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 61 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafDescent.isInvertible_of_isLocallyTrivial`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
