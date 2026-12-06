# The Cartier adjunction calculation after derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierDerivedSheafHomTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an effective Cartier divisor `i : D ⟶ X` with normal sheaf `N = i^*𝒪_X(D)`, `Stacks.Divisors.pushforwardDerivedSheafHomExactSupportTensorIso` identifies the derived pushforward of the exact-support right adjoint applied to any `K ∈ D(𝒪_X)` with `K ⊗ᴸ (i_*N)[−1]`, on the ambient scheme, with derived categories at the local instance `HasDerivedCategory.standard`.

The ambient derived sheaf Hom has first argument the derived pushforward of the structure sheaf of `D`. Closed-immersion pushforward is exact, so that argument is simply `i_*𝒪_D` in degree zero. It is perfect, and its derived dual is `i_*N` placed in degree one. The tensor-dual formula gives the stated isomorphism. The isomorphism lives on `X`; the file does not descend it to D(𝒪_D).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHomTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
