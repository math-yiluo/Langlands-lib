# Structure algebras of schemes over a base

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ S of schemes, `pushforwardAlgebra` is the sheaf of 𝒪_S-algebras f_* 𝒪_X, an object of `Stacks.RelativeSpec.AlgebraSheaf S` with structure map `f.c`. `pushforwardAlgebraMapAux` attaches to u : X ⟶ Y and p : Y ⟶ S the map p_* 𝒪_Y ⟶ (u ≫ p)_* 𝒪_X. For a morphism f : X ⟶ Y in `Over S`, `pushforwardAlgebraMap` composes it with the transport along `Over.w f`, giving a map in the opposite direction. By `pushforwardAlgebraMap_app` (through `pushforwardAlgebraMapAux_app` and `preimage_le_preimage_preimage`) its sections over an open U of S are `f.left.appLE (Y.hom ⁻¹ᵁ U) (X.hom ⁻¹ᵁ U)`. `pushforwardAlgebraMap_id` and `pushforwardAlgebraMap_comp` follow from the identity and composition formulas for `appLE`.

The instance `hasPushouts_topCatSheafCommRingCat` provides pushouts of sheaves of commutative rings on a topological space. For g : T ⟶ S, `algebraPullback` takes the inverse image of an algebra sheaf and pushes it out along `inverseImageStructureMap g` : g⁻¹ 𝒪_S ⟶ 𝒪_T. `algebraPullbackMap` is the canonical map from the inverse image into this pushout, and `algebraPullback_isPushout` records the pushout square. For X over S, `pushforwardBaseChangeMap` is the map of ring sheaves g⁻¹(f_* 𝒪_X) ⟶ f′_* 𝒪_{X ×_S T}, obtained by adjunction from the map on pushed-forward structure sheaves induced by the projection X ×_S T ⟶ X. It is not asserted to be an isomorphism.

The module docstring announces the categories of schemes affine over S and of quasi-coherent algebras, the pushforward functor on them, and the structure `AffineAlgebraAntiEquivalence`; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 13 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
