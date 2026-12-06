# Sections in a local frame

Module `StacksFrontier.AlgebraicGeometry.Divisors.CartierRegular.FrameSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be a module sheaf on a scheme X, `U ⊆ X` open, and `e : L|_U ≅ 𝒪_U` an isomorphism of module sheaves over the slice site. `Stacks.Divisors.frameSections` is the `Γ(X, U)`-linear equivalence `Γ(L, U) ≃ₗ Γ(X, U)` obtained by evaluating e at `id_U`, the terminal object in that site. The isomorphism is supplied as data; U need not be affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/CartierRegular/FrameSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
