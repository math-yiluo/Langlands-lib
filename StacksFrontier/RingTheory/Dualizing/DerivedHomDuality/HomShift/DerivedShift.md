# Target shifts of derived Hom

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.HomShift.DerivedShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `Ω` an object of `D(A)` (standard model, modules in universe `max u v`); no dualizing hypothesis is needed.

- `Dualizing.dualizingDerivedHomShiftIso`: `RHom_A(−, Ω[i]) ≅ RHom_A(−, Ω)[i]` as contravariant functors on `D(A)`, the functor being `Dualizing.dualizingDerivedHomFunctor`.
- `Dualizing.dualizingDerivedHomShiftIsoOfModel`: the same for `Ω` given with an isomorphism to the image of a K-injective complex `J` of `ULift A`-modules.

In the namespace `StacksDraft.DerivedHom.HomShift`:

- `exists_isKInjective_model`: every object of `D(R)` is isomorphic to the image of a K-injective complex.
- `scalarLocalization`: localization of complexes of `ULift A`-modules followed by the scalar equivalence to `D(A)`; `scalarLocalization_isLocalization` says it is a localization at quasi-isomorphisms, and `scalarEquivalenceCommShift` that the scalar equivalence commutes with shifts.
- `derivedHomModelIso_naturality`, `derivedHomModelComparison`: the K-injective Hom-complex model of derived Hom into `J` is natural in the source complex.
- `derivedHomShiftIsoOfModel`: the shift identification for a K-injective `J`, obtained by lifting the cochain-level `homComplexIntoShiftIso` through the localization with `Localization.liftNatIso`.

The general case picks a K-injective model of `Ω`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/HomShift/DerivedShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.dualizingDerivedHomShift`, `Dualizing.dualizingDerivedHomShift_naturality`, `StacksDraft.DerivedHom.HomShift.dualizingDerivedHomFunctor_eq_flip`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
