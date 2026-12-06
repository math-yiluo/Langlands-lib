# Direct image of modules along an isomorphism of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.DirectImageAlongAnIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with the space, ring and module universes all equal. `directImageRingHom f` is the map 𝒪_Y → f_*𝒪_X on structure sheaves of rings, and `directImage f` is the direct image functor from 𝒪_X-modules to 𝒪_Y-modules, the pushforward of module sheaves along this map.

## Main definitions and results

- `directImageRingHom_comp`, `directImageComp` and `directImageId`: the comparison map of g ∘ f is that of g followed by g_* of that of f, (g ∘ f)_* ≅ g_* ∘ f_*, and the direct image along the identity is the identity functor.
- `moduleEquivOfIso e`: for an isomorphism e : X ≅ Y, the equivalence between 𝒪_X-modules and 𝒪_Y-modules given by the direct images along e and its inverse. Its functor is additive and preserves finite limits and finite colimits (`moduleEquivOfIso_preservesFiniteLimits`, `moduleEquivOfIso_preservesFiniteColimits`).
- `directImageRingHom_isIso`: for an isomorphism e, the comparison map of e is an isomorphism.
- `isIso_unitToPushforwardObjUnit`: on general sites (all universes equal), if a map ψ of sheaves of rings along a continuous functor is an isomorphism, so is Mathlib's map from the unit module to the pushforward of the unit module.
- `moduleEquivStructureModuleIso` and `moduleEquivFiniteFreeIso`: the equivalence sends 𝒪_X to 𝒪_Y and 𝒪_X^{⊕n} to 𝒪_Y^{⊕n}, the latter because it preserves biproducts.
- `isDirectSummandOfFiniteFree_moduleEquiv` and `isStrictlyPerfect_moduleEquiv`: the equivalence carries direct summands of finite free modules to direct summands of finite free modules, and strictly perfect complexes to strictly perfect complexes.

The equivalence is built with `Equivalence.mk` from the composition and identity isomorphisms and the equalities e.hom ≫ e.inv = 𝟙 and e.inv ≫ e.hom = 𝟙. The file cites Tag 08CB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/DirectImageAlongAnIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.PseudoCoherence.instAdditiveOXModDirectImage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
