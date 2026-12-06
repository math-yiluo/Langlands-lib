# Tensor powers, nonvanishing and ampleness under pullback

Module `StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a site `(C, J)` whose ring presheaf is a sheaf, with `J.WEqualsLocallyBijective AddCommGrpCat` and `HasWeakSheafify J AddCommGrpCat`. For invertible module sheaves `L`, `M` and `e : L ≅ M`, `tensorPowerCongr e n : L^⊗n ≅ M^⊗n` for `n : ℕ`, defined by induction: the identity in degree zero, and in degree `n + 1` the previous comparison tensored with `e`, through the successor isomorphisms `tensorPowerSuccIso`.

For a morphism of schemes `f : X ⟶ Y`, `L` invertible on `Y` and `f^*L` invertible on `X` (an instance hypothesis), `pullbackTensorPowerIso f L n : f^*(L^⊗n) ≅ (f^*L)^⊗n` for `n : ℕ`. In degree zero it is the isomorphism `f^*𝒪_Y ≅ 𝒪_X`, and it uses the comparison of pullback with tensor products (Tag 01CD) at each step. `nonvanishingOpen_pullbackTensorPowerIso` states that the nonvanishing open of the pullback of a global section `s` of `L^⊗n`, carried across this isomorphism, is `f⁻¹ᵁ` of the nonvanishing open of `s`, for every `f`.

If `f` is an isomorphism, `isAmple_pullback_of_isIso` shows that `StacksIsAmple Y L` implies `StacksIsAmple X (f^*L)`: quasi-compactness passes along the homeomorphism, and the preimages of the witnessing affine nonvanishing opens are affine.

The module docstring also announces invariance of ampleness under isomorphism of invertible sheaves, transport of the existence of an ample sheaf along an isomorphism, and its symmetry in the factors of a fibre product; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13.1 | `nonvanishingOpen_pullbackTensorPowerIso` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleTransport/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_isIso`, `AlgebraicGeometry.Scheme.Modules.exists_isAmple_pullback_comm`, `AlgebraicGeometry.Scheme.Modules.isAmple_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
