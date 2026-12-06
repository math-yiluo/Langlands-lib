# Sheaf pushforward along a closed embedding

Module `StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file computes the stalks of a sheaf pushed forward along a closed embedding at points off the image, and proves that pushforward along an inducing map is fully faithful. The value category C is arbitrary, with objects in any universe and morphisms in the universe v of the points of Z and X.

## Main results

In `ClosedImmersionSheaves`, for a continuous map i : Z ⟶ X and a sheaf F on Z with values in C, `isTerminalPushforwardObj` shows that the sections (i_*F)(V) = F(i⁻¹V) over an open V with empty inverse image are terminal, as F is a sheaf. If C has colimits of size v and x lies in such an open W, `pushforwardStalkIsoOfEmptyPreimage` makes the germ (i_*F)(W) ⟶ (i_*F)ₓ an isomorphism. The inverse comes from the stalk colimit and is checked by restricting neighbourhoods to their intersections with W.

For a closed embedding i and a point x outside its image, `isTerminalStalkPushforwardOfNotMemRange` takes the open complement of the image as W, so the stalk (i_*F)ₓ is terminal in C (Tag 00AE). The isomorphism (i_*F)_{i z} ≅ F_z at points of the image is Mathlib's `TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing`, which the file cites.

For an inducing map i, `presheafPushforwardFullyFaithful` and `sheafPushforwardFullyFaithful` give full faithfulness of pushforward on presheaves and on sheaves. Every open of Z is the inverse image of its image under Mathlib's right adjoint `IsInducing.functor` of `Opens.map i`, so that adjunction has invertible counit; after passing to opposite categories and precomposition on presheaves its unit is invertible and its left adjoint is i_*. The sheaf case follows because the forgetful functor from sheaves to presheaves is fully faithful.

`Stacks.subsetInclusion` is the inclusion of a subset Z of X as a morphism `TopCat.of Z ⟶ X`; nothing in the definition uses that Z is closed.

## Watch for

The module docstring also announces that the counit i⁻¹i_* ⟶ id of the pullback–pushforward adjunction is an isomorphism; the file does not prove it, and its section on the counit is empty. The table below gives the places in EGA for the stalk results.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00AE](https://stacks.math.columbia.edu/tag/00AE) | `isTerminalStalkPushforwardOfNotMemRange` |  |
| [00AE](https://stacks.math.columbia.edu/tag/00AE) | `TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing` | The stalk of `i_* F` at a point `i z` of the closed subset `Z` is   `F_z`, via the canonical comparison map `stalkPushforward`. Mathlib proves this for any   inducing map, and a closed embedding is inducing. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.2.5 | `isTerminalStalkPushforwardOfNotMemRange` | zero stalks outside X |
| EGA | 0 3.4.5 | `TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/ClosedImmersion/Pushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `ClosedImmersionSheaves.sheaf_pullback_pushforward_counit_isIso`, `Stacks.subsetInclusion_isClosedEmbedding`, `Stacks.subsetInclusion_isInducing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
