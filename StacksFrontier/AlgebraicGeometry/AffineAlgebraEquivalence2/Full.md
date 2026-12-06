# Recovering an over-morphism from a structure-algebra map

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Full`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be schemes over S, with structure morphism `Y.hom` affine, and let ψ : `pushforwardAlgebra Y.hom ⟶ pushforwardAlgebra X.hom` be a map of 𝒪_S-algebras. For an open V of S, `algHomApp` is the component Γ(Y, `Y.hom ⁻¹ᵁ V`) ⟶ Γ(X, `X.hom ⁻¹ᵁ V`), compatible with the structure maps (`algHomApp_w`) and with restriction (`algHomApp_naturality`). When V is affine, `Y.hom ⁻¹ᵁ V` is affine, so this ring map determines a morphism `localHom` from the open subscheme `X.hom ⁻¹ᵁ V` to Y landing in `Y.hom ⁻¹ᵁ V` (`localHom_le_preimage`, `localHom_appLE`), and `localHom_comp_hom` says it lies over S.

Naturality of the ring map and the uniqueness of a morphism landing in an affine open give compatibility with shrinking the affine open (`homOfLE_comp_localHom`, using `ιTopIso_comp_homOfLE_appTop`). On an overlap, `resLE_comp_localHom` and `localHom_comp_eq` refine by affine opens of the base and check equality locally. The cover `affinePreimageCover` by the preimages of the affine opens of S therefore glues these maps into `gluedHom` (`ι_comp_gluedHom`), which lies over S by `gluedHom_comp_hom`, giving `overHomOfAlgebraHom` : X ⟶ Y in `Over S`. `gluedHom_appLE` identifies its section maps over affine opens with the components of ψ, and `pushforwardAlgebraMap_overHomOfAlgebraHom` concludes that the map on pushed-forward structure sheaves of `overHomOfAlgebraHom ψ` is ψ, since affine opens form a basis of S. Affineness is needed on the target, not the source. Fullness is stated in this form only; no `Full` instance for the pushforward functor is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Full.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 18 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.full_affinePushforwardAlgebraFunctor`, `Stacks.AffineAlgebraEquivalence.full_affineQuasicoherentPushforwardFunctor`, `Stacks.AffineAlgebraEquivalence.isOpenCover_preimage_affineOpens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
