# Pullback squares for products over a terminal object

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.TerminalPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with a terminal object and pullbacks, `Pair S A B` is the fibre product of S × A and S × B over S, the products being taken over the terminal object. For σ : A × B ⟶ D, `prodMap` retains the A, B coordinates and `baseChangeMap` maps to S × D by retaining S and applying σ; it is a morphism over S through the first projection (`baseChangeMap_comp_fst`). `isPullback_baseChangeMap` makes the resulting square over D cartesian. Its cone lift pairs the supplied S-coordinate with each of the two factor coordinates; uniqueness follows by the universal properties of the constituent pullbacks. `baseChangeMap_mem` transfers any property stable under base change from σ to that map.

For b : S' ⟶ S, `baseMap` acts by b in the first coordinate and the identity on A; `isPullback_baseMap` proves its square with the first projections is cartesian.

The module docstring also announces that `Pair S A B` is the product of S × A with B over the terminal object; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/TerminalPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 29 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.CategoryTheory.TerminalPullback.isPullback_prodSnd`, `Stacks.CategoryTheory.TerminalPullback.prodConeLift`, `Stacks.CategoryTheory.TerminalPullback.prodConeLift_comp_pair_fst`, `Stacks.CategoryTheory.TerminalPullback.prodConeLift_comp_pair_fst_assoc`, `Stacks.CategoryTheory.TerminalPullback.prodConeLift_comp_pair_snd`, `Stacks.CategoryTheory.TerminalPullback.prodConeLift_comp_pair_snd_assoc`, `Stacks.CategoryTheory.TerminalPullback.prodSnd`, `Stacks.CategoryTheory.TerminalPullback.prodSnd_eq`, `Stacks.CategoryTheory.TerminalPullback.prodSnd_eq_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
