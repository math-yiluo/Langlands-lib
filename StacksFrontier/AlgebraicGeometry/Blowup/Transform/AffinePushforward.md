# Affine direct image of strict-transform sheaves

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.AffinePushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let g : X ⟶ Y be an affine morphism over S (with f : Y ⟶ S), F a quasi-coherent module on X, b : S' ⟶ S a morphism and E ideal sheaf data on S' such that the inclusion of the complement of its support is quasi-compact. `baseChangeInducedMap` is the base change g' : X ×_S S' ⟶ Y ×_S S'; `isPullback_baseChangeInducedMap` shows the square with g cartesian, so g' is affine. `baseChangePushforwardIso` is the base-change isomorphism pr_Y^* g_* F ≅ g'_* pr_X^* F (Tag 02KG). `sheafPushforwardIso` identifies g'_* of the strict transform of F with the strict transform of g_* F, both on Y ×_S S', and `exists_sheafPushforwardIso` adds the compatibility with the two quotient maps. `strictTransformSheafPushforwardIso` is the case of the blowup b of S in I with E its exceptional ideal (Tag 080G). These are the strict-transform sheaves on the fibre products, not modules on the strict-transform schemes.

The proof applies the universal property `Stacks.StrictTransform.exists_iso` to g'_* of the quotient map composed with the base-change isomorphism. That map is an epimorphism, because direct image along an affine morphism carries epimorphisms of quasi-coherent modules to epimorphisms (`epi_pushforward_map_of_isAffineHom`, from Tag 01SB); it is an isomorphism off the exceptional preimage, because direct image commutes with restriction to an open of the target (`isIso_restrictFunctor_map_pushforward_map`); and its target has no nonzero sections supported on the exceptional preimage (`supportedSections_pushforward_eq_zero`). These last two lemmas hold for any morphism of schemes. `isIso_restrictFunctor_map_unit_of_section` shows that, for g with fully faithful direct image, the unit M ⟶ g_* g^* M is an isomorphism over any open of Y that factors through g.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080G](https://stacks.math.columbia.edu/tag/080G) | `strictTransformSheafPushforwardIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/AffinePushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
