# The pullback–pushforward adjunction for algebra sheaves

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.Adjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism g, `algebraPushforward` sends an algebra sheaf to its direct image, with structure map composed with the map from the target structure sheaf to the direct image of the source structure sheaf. The functor `algebraPullback`, defined in an imported file, sends an `𝒪_S`-algebra `A` to `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T`: inverse image followed by pushout along `g⁻¹𝒪_S ⟶ 𝒪_T`.

`algebraPullbackPushforwardAdjunction` combines the adjunction for inverse and direct image of ring sheaves with the adjunction for changing the ring sheaf underneath an algebra. The right-adjoint comparison uses the equality between the adjoint of the inverse-image structure map and the original direct-image structure map. `homEquiv_right` reads the adjunct of `u : g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T ⟶ B` on underlying ring sheaves: it is the ring-sheaf adjunct of `u` composed with the canonical map `g⁻¹A ⟶ g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T`. The module docstring also lists an identification of the direct image of `q_*𝒪_Y` with `(q ≫ g)_*𝒪_Y`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/Adjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.algebraPushforward_pushforwardAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
