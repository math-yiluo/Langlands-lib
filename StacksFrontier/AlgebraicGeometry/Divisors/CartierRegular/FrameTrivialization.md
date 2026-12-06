# The sectionwise maps of a local frame

Module `StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.FrameTrivialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module sheaf L on a scheme X, an open `U ⊆ X`, and an isomorphism `e : L|_U ≅ 𝒪_U` on the slice site of U, `Stacks.Divisors.frameTrivialization` gives a `Stacks.SheafDescent.Trivialization`. At each inclusion `W ⊆ U` its map `Γ(L, W) ≃ Γ(X, W)` is evaluation of e at `W → U` and is linear over `Γ(X, W)`. Its restriction compatibility is the naturality of e for arrows in the slice. The construction starts with a given frame and requires neither an affine open nor a globally invertible L. The result announced in the module docstring, that its map over U itself is the frame-sections equivalence of U, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/CartierRegular/FrameTrivialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Divisors.triv_frameTrivialization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
