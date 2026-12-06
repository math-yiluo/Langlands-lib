# Embedding a pushforward from an integral closed subscheme

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.GenericIdealPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z ⟶ X between locally Noetherian schemes, `exists_coherent_pushforward_iso` descends a coherent module killed by the ideal of i to a coherent module on Z, via the closed-immersion equivalence of Tag 087T.

`isIso_restrictFunctor_map_of_le` says that a morphism which is an isomorphism after restriction to an open is one after restriction to any smaller open. `isIso_restrictFunctor_map_pushforward` shows that if f is an isomorphism after restriction to an open VZ of Z, then i_* f is one after restriction to any open V of X with i⁻¹(V) ≤ VZ, since on sections over W the direct image of f is f on sections over i⁻¹(W). For a closed immersion, `pushforwardOpen i VZ` is the complement of the image of the complement of VZ, an open of X because a closed immersion is a closed map; it contains the image of every point of VZ (`mem_pushforwardOpen`) and its preimage lies in VZ (`preimage_pushforwardOpen_le`).

For X Noetherian and Z locally Noetherian, the theorem `exists_idealCoproduct_pushforward_of_annihilator` starts with a coherent submodule A of F killed by that ideal and agreeing with F on a neighbourhood of i(ξ). Given the generic embedding construction on Z, it gives a coherent pushforward of a finite sum of a coherent ideal on Z, embedded in F and agreeing with F near i(ξ). The open used to transport an isomorphism to X is the intersection of that neighbourhood with `pushforwardOpen i VZ`, for the trivializing open VZ on Z.

For Noetherian X and an integral closed subscheme Z with generic point ξ, `exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint` is Tag 01YE: for a coherent F whose stalk at i(ξ) is killed by the maximal ideal, there are r, a coherent ideal sheaf I ⊆ 𝒪_Z with i_*(I^{⊕ r}) coherent, and a monomorphism i_*(I^{⊕ r}) ⟶ F that is an isomorphism over a neighbourhood of i(ξ). The proof obtains A by the annihilator construction and supplies the integral case on Z, `exists_idealCoproduct_mono_isIso_near_genericPoint`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YE](https://stacks.math.columbia.edu/tag/01YE) | `exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericIdealPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
