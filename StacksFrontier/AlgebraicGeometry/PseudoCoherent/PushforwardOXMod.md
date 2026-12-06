# Exact pushforward for a closed embedding of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardOXMod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines pullback and pushforward of module sheaves along a morphism `i : Z ⟶ X` of ringed spaces (`pullbackOXMod`, `pushforwardOXMod`), their adjunction `i^* ⊣ i_*` (`pullbackPushforwardAdjunctionOXMod`) and `i_*𝒪_Z` (`pushforwardStructureModule`), in the module categories used for pseudo-coherence; they restate existing constructions. Pushforward is additive and preserves finite limits. It also preserves finite colimits if the underlying continuous map is a closed embedding (`preservesFiniteColimits_pushforwardOXMod`, Stacks 08KS).

Under that last hypothesis `derivedPushforwardOXMod` is induced on unbounded derived categories by degreewise pushforward, with no need for a resolution. It commutes with shifts and is triangulated (instances `commShift_derivedPushforwardOXMod`, `isTriangulated_derivedPushforwardOXMod`), so it preserves distinguished triangles (`map_distinguished_derivedPushforwardOXMod`), and `derivedPushforwardOXModFactors` gives the comparison on representing complexes. Independently, `pushforwardFiniteFreeIso` identifies the pushforward of a finite free sheaf with the corresponding finite direct sum of copies of the pushed-forward structure sheaf.

The module docstring also announces that `i_*` is an exact functor in bundled form and that `derivedPushforwardOXMod` is a right derived functor of `i_*`, and refers to a lemma equating the two spellings of the structure sheaf of rings; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardOXMod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exactFunctor_pushforwardOXMod`, `AlgebraicGeometry.RingedSpace.isRightDerivedFunctor_derivedPushforwardOXMod`, `AlgebraicGeometry.RingedSpace.structureSheafOfRings_eq_ringSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
