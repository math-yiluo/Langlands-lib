# Quasi-coherent cohomology of affine derived direct images

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffinePushforwardQuasiCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A right derived functor whose structure map is invertible at every K-injective complex preserves lower cohomological bounds (`Stacks.SmallDerivedCategory.isGE_obj_of_isGE`, Tag 05TC part (1)). For an arbitrary morphism of schemes `f` this gives `isGE_derivedPushforward_obj`, and `isIso_homologyFunctor_map_derivedPushforward_truncLEι`: the map `Hⁱ(Rf_*(τ_{≤ a}E)) ⟶ Hⁱ(Rf_*E)` is invertible for `i ≤ a` (Tag 08D4 part (1)), by lower vanishing of the other piece of the truncation triangle.

For affine f and a quasi-coherent sheaf placed in one degree, the cohomology of its derived pushforward is quasi-coherent (`isQuasicoherent_homologyFunctor_derivedPushforward_singleFunctor_obj`): by `prop_homologyFunctor_obj_singleFunctor_obj` these cohomology sheaves are higher direct images Rᵖf_*M, which are quasi-coherent for affine f. For arbitrary E with quasi-coherent cohomology, `isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom` reduces degree i to this single-degree case. The affine upper-bound comparison discards degrees below i, and the general lower-bound comparison discards degrees above i; the remaining object has its only cohomology in degree i. This proves the affine case of Tag 08D5(1).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardQuasiCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
