# Perfect derived coextension in a larger module universe

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityBundlePerfectAnyModuleUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse` (Tag 0BZE): let `f : R →+* A` be a map of commutative rings in universe `u` making `A` a perfect `R`-module, and `L` a complex of `A`-modules in universe `max v u` whose class in `D(A)` is isomorphic to `RHom_R(A, R)`, the value of `Dualizing.derivedHom f` at `ULift R` placed in degree zero. Then `Dualizing.derivedHom f ≅ (canonicalDerivedTensorChangeOfRings f L).F`, the derived change-of-rings tensor product of Tag 06Y6.
- `Dualizing.isPerfectModule_ulift_ringEquiv`: under `ULift.ringEquiv`, `ULift A` is a perfect `ULift R`-module.
- `StacksDraft.DerivedRingEquivIso.derivedTensorRingEquivIsoG`: total left derived functors of tensoring with corresponding complexes `N` over `C` and `N'` over `C'` agree across the equivalence of derived categories induced by a ring isomorphism `C' ≃+* C`.
- `StacksDraft.DerivedRingEquivIso.derivedTensorBundleRingEquivIsoOfFactorIso`: the derived change-of-rings tensor product of a bundle is carried along ring isomorphisms of source and target when the tensor factors correspond.
- `CochainComplex.DerivedTensor.canonicalDerivedTensorUniverseIso`: the canonical bundle read with universe parameter `v` or `max v u` has isomorphic derived tensor functors.

The main result renames the rings to `ULift.{max v u} R` and `ULift.{max v u} A`, whose universe is the module universe, applies `Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect` there to the image of `L`, and carries derived coextension (`StacksDraft.DerivedRingEquivIso.derivedHomRingEquivIso`), derived extension and the derived tensor product back across the scalar equivalences. For `derivedTensorRingEquivIsoG`, both sides are left derived functors of one ordinary functor, which the canonical bundle along `C → C'` supplies, so uniqueness of derived functors applies.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZE](https://stacks.math.columbia.edu/tag/0BZE) | `nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse` | in the derived change-of-rings shape of Tag 06Y6, at an arbitrary module universe above the ring universe, with no carried hypothesis |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityBundlePerfectAnyModuleUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
