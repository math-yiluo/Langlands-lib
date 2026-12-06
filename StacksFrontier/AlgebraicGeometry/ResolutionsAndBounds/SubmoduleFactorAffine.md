# Factorization through a subsheaf by local membership

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubmoduleFactorAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : P → M` be a morphism of `𝒪_X`-modules on a scheme X, and Q a submodule sheaf of M. Suppose that for every `a ∈ P(W)` and point `p ∈ W` there exists an open `V ⊆ W` containing p with `f_V(a|_V) ∈ Q(V)`. `AlgebraicGeometry.factorThruOfLocalMem` gives a morphism `P → Q` by codomain restriction of f. By naturality the indicated values are the restrictions of `f_W(a)`; local membership in the subsheaf gives `f_W(a) ∈ Q(W)`, allowing codomain restriction. The hypothesis uses neighborhoods in each W, with no specified affine cover.

The module docstring also announces a factorization from a hypothesis on affine opens only, and lemmas saying that the factorizations composed with the inclusion of Q give f; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubmoduleFactorAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.factorThruOfForallAffineOpens`, `AlgebraicGeometry.factorThruOfForallAffineOpens_ι`, `AlgebraicGeometry.factorThruOfForallAffineOpens_ι_assoc`, `AlgebraicGeometry.factorThruOfLocalMem_ι`, `AlgebraicGeometry.factorThruOfLocalMem_ι_assoc`, `AlgebraicGeometry.val_factorThruOfForallAffineOpens_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
