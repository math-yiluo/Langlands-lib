# Upper cohomological bounds for affine derived pushforward

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffinePushforwardBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If f⁻¹(V) is affine, the preimage section functor on module sheaves sends a quasi-coherent sheaf to an object with zero higher right derived sections, by affine acyclicity (`isZero_rightDerivedPlus_preimageSections_of_isAffineOpen`). The file also shows that restriction of scalars, and hence sections over f⁻¹(V), preserve countable products.

`isLE_derivedPreimageSections_obj` proves that the derived section object over f⁻¹(V) retains an upper bound b on cohomology for an input with quasi-coherent cohomology, when f⁻¹(V) is affine: the bound b + N − 1 for derived functors whose higher terms vanish from degree N is applied with N = 1. Testing on the affine basis of the target yields `isLE_derivedPushforward_obj_of_isAffineHom` for affine f, the affine case of Tag 08D5(2).

`isIso_homologyFunctor_map_derivedPushforward_truncGEπ` then shows that the canonical map `Hⁱ(Rf_*E) ⟶ Hⁱ(Rf_*(τ_{≥ b}E))` is invertible for `i ≥ b`, by applying the upper bound to the lower piece of the truncation triangle. The bound and comparison use the quasi-coherent cohomology hypothesis, and all statements are at the standard model of the derived categories.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
