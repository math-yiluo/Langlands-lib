# Stalks of a direct image where the preimages of neighbourhoods are cofinal

Module `StacksFrontier.Topology.Sheaves.Stalk.PushforwardLocalIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a continuous map, x a point of X, and C a category with colimits of size v, where X and Y are in `TopCat.{v}`. Suppose that every open neighbourhood W of x contains f⁻¹V for some open neighbourhood V of f(x). `TopCat.Presheaf.isIso_stalkPushforward_of_exists_preimage_le` proves that for every C-valued presheaf F on X the comparison map (f_*F)_{f(x)} ⟶ F_x (Mathlib's `stalkPushforward`) is an isomorphism.

`preimageLeSup f W` is the largest open V of Y with f⁻¹V ⊆ W, the supremum of all such V (`preimage_preimageLeSup_le`, `le_preimageLeSup`, `preimageLeSup_mono`). Under the hypothesis it contains f(x), so it defines `openNhdsMapRightAdjoint f x h`, a right adjoint of the preimage functor from neighbourhoods of f(x) to neighbourhoods of x (`openNhdsMapAdjunction`). That functor is therefore initial (`initial_openNhds_map`), and the stalk comparison is the induced isomorphism of colimits.

The hypothesis concerns the single point x. It holds at every point when f is inducing, the case of Mathlib's `stalkPushforward_iso_of_isInducing`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.4.5 | `isIso_stalkPushforward_of_exists_preimage_le` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Stalk/PushforwardLocalIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
