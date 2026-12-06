# Stalkwise bijectivity from a neighborhood of sectionwise bijectivity

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.BijStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`BijStalk` means that a map of modules on a scheme induces a bijection on the stalk at `x`. If a presheaf map is bijective on sections over every open inside a neighborhood `W` of `x`, `pstalkHom_bijective_of_app_bijective_le` gives a stalk bijection: use representatives on smaller neighborhoods and test equality after further restriction.

`BijStalk.whiskerLeft` applies the same neighborhood hypothesis to a sheaf map `f` to prove that `A ◁ f` (that is, `A ⊗ f`) is bijective at `x`. Tensoring each sectionwise linear equivalence gives a linear equivalence, and sheafification leaves stalks unchanged. With the right unitor, `bijective_mapFun_mulRight_of_app_bijective` gives the corresponding assertion for multiplication by `f : 𝟙_ X.Modules ⟶ L`, the map `mulRight F f : F ⟶ F ⊗ L`.

Given an isomorphism `ψ : L ⊗ N ≅ 𝒪_X` in the sheaf tensor construction, `app_bijective_of_le_nonvanishingLocus` verifies sectionwise bijectivity of the map from the free rank-one sheaf defined by a global section `s` of `L` on all subopens of an open `W ⊆ X_s`, by checking the stalks there.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/BijStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionProduct.BijStalk.of_comp_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
