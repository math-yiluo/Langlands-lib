# Finite derived coextension preserves dualizing complexes

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.DerivedCoextensionIsDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `Dualizing.isDualizingComplex_derivedHom_of_finite` (Stacks Tags 0AX0 and, for surjections, 0A7I): let `f : A →+* B` be a finite homomorphism of Noetherian rings and `ω` a dualizing complex over `A`. Then `RHom_A(B, ω)` (`(Dualizing.derivedHom f).obj ω`) is a dualizing complex over `B`. Noetherianity of `B` is a hypothesis because `IsDualizingComplex` is only stated over a Noetherian ring.
- `Dualizing.nonempty_endLinearEquiv_derivedHom`: for `A` Noetherian, `f` finite and `ω` dualizing, `End_{D(B)}(RHom_A(B, ω)) ≃ₗ[B] B`.

The theorem is `isDualizingComplex_derivedHom_of_finite_of_endLinearEquiv`, which reduces the three conditions to this `B`-linear isomorphism. The isomorphism starts from `exists_endAddEquiv_hom_derivedTensorUnit`, an additive identification of the endomorphisms with `Hom_{D(A)}(𝟙, B[0])` under which `b` acts by multiplication on `B[0]`, and then identifies that group with `B`:

- `Dualizing.derivedTensorUnitModule`, `Dualizing.derivedTensorUnitIsoSingle`: the tensor unit of `D(A)` is the lifted ring `ULift A` in degree 0.
- `Dualizing.singleHomAddEquiv`, `Dualizing.singleHomAddEquiv_comp_map`, `Dualizing.preimage_comp_map`: maps between modules in degree 0 in `D(A)` are module maps, the single-complex functor being fully faithful.
- `Dualizing.derivedTensorUnitModuleHom`: `A`-linear maps out of the lifted ring are their values at `1`.

Following `b` through these steps shows that the composite is `B`-linear, not just additive.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AX0](https://stacks.math.columbia.edu/tag/0AX0) | `isDualizingComplex_derivedHom_of_finite` |  |
| [0A7I](https://stacks.math.columbia.edu/tag/0A7I) | `isDualizingComplex_derivedHom_of_finite` | the surjective case, a surjection being a finite ring map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/DerivedCoextensionIsDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.targetMul_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
