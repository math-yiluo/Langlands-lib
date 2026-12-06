# Coreflections onto common kernels of triangulated localizations

Module `StacksFrontier.RingTheory.Dualizing.LocalCohomology.Coreflection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be an additive triangulated endofunctor commuting with shifts on a pretriangulated category, with a natural map `η : 𝟭 ⟶ F`. Assume both `η_{F X}` and `F(η_X)` are invertible for all `X`. In `exists_fiber_localization`, a distinguished triangle `Y → X → F X → Y[1]` has `F Y = 0`, and composition with its first arrow is a bijection `Hom(W, Y) ≃ Hom(W, X)` whenever `F W = 0`. This follows by rotating a cone triangle and using exactness of `Hom(W, -)` and vanishing of maps into localized objects and their shifts.

For a finite family of such functors preserving one another's kernels, `exists_finite_localization_coreflection` iterates the construction, using each distinguished triangle to retain all previous vanishing conditions. For an exact additive endofunctor of an abelian category, `complexUnit` applies `η` termwise and `derivedUnit` descends it through quasi-isomorphism localization. `derivedUnit_obj_isIso` and `derivedUnit_map_isIso` transfer the corresponding invertibility hypotheses by checking representatives. `isZero_iff_homology` detects the zero derived object by vanishing of every cohomology object. See [Stacks 0A6R](https://stacks.math.columbia.edu/tag/0A6R).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalCohomology/Coreflection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
