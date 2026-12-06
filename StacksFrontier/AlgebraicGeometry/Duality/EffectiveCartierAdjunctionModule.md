# Module adjunction for an effective Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierAdjunctionModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an effective Cartier divisor `i : D → X`, write `N=i^*𝒪_X(D)` for the normal sheaf and `a` for the right adjoint of derived pushforward given by derived sheaf Hom with exact support. For any module sheaf `M` on `X`, `Stacks.Divisors.nonempty_homologyOne_derivedSheafHomExactSupport_iso` gives an isomorphism (stated with `Nonempty`) between the degree-one cohomology of `a(M[0])` and `N ⊗ i^*M` on `D`, with derived categories at the local instance `HasDerivedCategory.standard`.

The tensor calculation on `X` yields degree-one cohomology `M ⊗ i_*N` after derived pushforward (`Stacks.Divisors.nonempty_homologyOne_pushforward_iso`), using the top cohomology of the derived tensor of the two single-degree objects. Symmetry and the ordinary projection formula identify this with `i_*(N ⊗ i^*M)` (`Stacks.Divisors.nonempty_tensor_pushforward_iso`). Exactness of pushforward identifies the cohomology with the pushforward of the required cohomology sheaf, and full faithfulness on module sheaves descends the isomorphism to `D`. No flatness or coherence is assumed for `M`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierAdjunctionModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
