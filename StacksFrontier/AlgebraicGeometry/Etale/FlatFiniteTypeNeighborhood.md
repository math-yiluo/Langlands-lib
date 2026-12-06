# Ordinary base change for affine pushforward

Module `StacksFrontier.AlgebraicGeometry.Etale.FlatFiniteTypeNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pullback square `hw : IsPullback g' f' f g` of schemes with f : X ⟶ S affine (`IsAffineHom f`) and a quasi-coherent 𝒪_X-module F, the canonical comparison g^* f_* F ⟶ f'_* g'^* F is invertible. The definition `affinePushforwardBaseChangeIso` packages this component of the base-change transformation as an isomorphism ([Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)), using the imported result that the comparison is an isomorphism for affine f. No flatness hypothesis on g is required.

The module docstring's results on flatness near a point of a morphism of finite type are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/FlatFiniteTypeNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.existsElementaryEtaleNeighborhoodFlatOver`, `AlgebraicGeometry.existsElementaryEtaleNeighborhoodFlatOverAt_of_closedImmersion`, `AlgebraicGeometry.exists_affineChart_finiteType`, `AlgebraicGeometry.exists_closedImmersion_affineSpace_of_locallyOfFiniteType`, `AlgebraicGeometry.isFlatOverAt_pullback_iff_of_isFlatAt`, `AlgebraicGeometry.isFlatOverAt_pullback_of_isFlatOverAt_pullback_pushforward`, `AlgebraicGeometry.isFlatOverAt_pushforward_finite_iff`, `AlgebraicGeometry.isOpen_isFlatOverAt_fiber_of_locallyOfFiniteType`, `AlgebraicGeometry.modulePullback_obj_eq_pullback_obj`, `AlgebraicGeometry.preimage_singleton_of_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
