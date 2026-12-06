# Perfect morphisms of schemes are affine-local

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.AffineLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasFiniteTorDimensionRingHom f` for a ring map R → S means that S placed in degree zero over R has some finite interval of canonical Tor amplitude. The predicate is local on ring maps (`finiteTorDimensionRingHom_propertyIsLocal`); `hasFiniteTorDimensionRingHom_iff_forall` compares it with the condition in every certified derived tensor model. The locality proof descends homology vanishing from finitely many principal localizations generating the unit ideal; compatibility with localization uses flat extension of scalars and addition of amplitude in towers.

For f locally of finite type, `exists_affine_openCover_perfect_iff_forall` proves Tag 0686: perfectness of the maps on sections for all certified derived tensor products on one affine cover of the target and affine covers of the preimages is equivalent to that condition on every compatible pair of affine opens. The proof treats pseudo-coherence and finite Tor dimension separately.

`RingHom.Perfect.propertyIsLocal` combines these two local properties. `perfect_eq_affineLocally` identifies scheme perfectness with the condition of having perfect section-ring maps on compatible affine opens, giving `hasRingHomProperty_perfect` and the explicit target-Zariski-local instance `perfect_isZariskiLocalAtTarget`. The module docstring also lists the equivalence of the cover condition with `Perfect` itself, which is not in this file.

Three public helpers serve the locality proof: `homologyIsoOfQuasiIso` (a quasi-isomorphism induces isomorphisms on homology), `projResComplex_kFlat` (the projective resolution of a module, as a cochain complex, is K-flat and termwise flat) and `hasTorAmplitude0DJF_of_isoComplex` (projective-resolution Tor amplitude, in the sense of Tag 0DJF, is invariant under isomorphism of complexes).

`HasFiniteTorDimensionRingHom` is this library's own notion. Source and target rings lie in one universe, as do the schemes and the index types of the covers.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0686](https://stacks.math.columbia.edu/tag/0686) | `exists_affine_openCover_perfect_iff_forall` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 27 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.extendScalarsAdditive`, `AlgebraicGeometry.perfect_iff_exists_affine_openCover`, `AlgebraicGeometry.perfect_isZariskiLocalAtSource`, `AlgebraicGeometry.perfect_respectsIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
