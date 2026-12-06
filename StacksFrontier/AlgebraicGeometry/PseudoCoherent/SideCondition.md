# Independence of the affine-space embedding in a pseudo-coherence test

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.SideCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite type between affine schemes, and let E be a derived module sheaf on X. `isPseudoCoherentFrom_some_iff_forall_fin` (Tag 09VC) says that if the derived pushforward of E is m-pseudo-coherent for one closed immersion of X into a finite-dimensional affine space over S factoring f, the same holds for every such immersion, and conversely.

It is `isPseudoCoherentFrom_some_iff_forall_of_transport_fin` (from another file), with its transport hypothesis supplied by the two halves of Tag 09VA and their side condition proved here as `isPseudoCoherent_singleFunctor_pushforward_unit_affineSpace`: for an affine S and a closed immersion p : 𝔸ᵃ_S → 𝔸ᵇ_S over S, the pushed-forward structure sheaf p_*𝒪, in degree zero, is pseudo-coherent. By `AffineSpace.exists_algHom_specMap`, p is, through `AffineSpace.isoSpecFin`, the spectrum of a surjection α of polynomial algebras over Γ(S, ⊤); the target of α is an m-pseudo-coherent module over its source for every m, which gives the side condition on the spectrum by Tag 08E7 for a module (`isPseudoCoherent_singleFunctor_pushforward_unit_specMap`), and `isPseudoCoherent_pushforward_isIso_iff` carries it back to 𝔸ᵇ_S. That a derived object which is m-pseudo-coherent for every m is pseudo-coherent (one representing complex for all m) is `RingedSpace.isPseudoCoherent_of_forall`, by Tag 08CC part (2).

The hypothesis that p lies over S is what makes α an algebra map; the module docstring notes that the side condition fails for closed immersions of affine spaces not over S. The derived categories are those of `HasDerivedCategory.standard`, made a local instance.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09VC](https://stacks.math.columbia.edu/tag/09VC) | `isPseudoCoherentFrom_some_iff_forall_fin` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/SideCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
