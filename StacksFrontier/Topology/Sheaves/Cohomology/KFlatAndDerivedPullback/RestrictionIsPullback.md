# Restriction to an open subspace is pullback

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlatAndDerivedPullback.RestrictionIsPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (one universe u) and U ⊆ X open, with open immersion j_U : (U, 𝒪_X|_U) → (X, 𝒪_X). Restriction of 𝒪_X-modules to U (`AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules`) is defined directly, as a pushforward along the functor Opens U → Opens X; pullback along a morphism of ringed spaces is the left adjoint of pushforward. The file shows they agree, for the ordinary (non-derived) functors.

## Main definitions

- `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.siteRestrictionAdjunction`: restriction to U is left adjoint to pushforward along j_U. It is Mathlib's adjunction between two pushforwards of sheaves of modules along adjoint functors of opens, whose two compatibilities with the maps of structure sheaves are checked sectionwise.
- `restrictModulesIsoPullback`: restriction to U is isomorphic to pullback along j_U, by uniqueness of left adjoints.
- `restrictModulesPullbackCompIso`: for f : X → Y and V ⊆ Y open, pulling back along f and restricting to f⁻¹(V) is isomorphic, naturally in the module, to restricting to V and pulling back along the restriction f|_{f⁻¹(V)} : f⁻¹(V) → V. Both composites are pullbacks along j_{f⁻¹(V)} ≫ f = f|_{f⁻¹(V)} ≫ j_V, using the isomorphism for pullback along a composite.
- `restrictComplexPullbackIso`: the same isomorphism applied degreewise to a cochain complex of 𝒪_Y-modules.

The instance `pullbackRestrictedMorphism_additive` and the lemmas `pullbackCompRestrictModules_additive`, `restrictModulesCompPullback_additive`, `pullbackCompRestrictModules_preservesZeroMorphisms` and `restrictModulesCompPullback_preservesZeroMorphisms` record that the functors involved are additive and preserve zero morphisms; they are stated so that the degreewise version can be formed, since instance search does not find them for these composites.

The docstring cites Tags 01E5, 08CB and 0D5S; the table lists the places in SGA 4 for the adjunction.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.4 | `siteRestrictionAdjunction` | special case |
| SGA | 4 Vbis 1.3.6 | `siteRestrictionAdjunction` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/RestrictionIsPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
