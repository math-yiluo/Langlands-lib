# Derived coextension by a perfect algebra as canonical tensor

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityBundlePerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect` (Tag 0BZE): let `f : R →+* A` be a map of commutative rings in one universe making `A` a perfect `R`-module (`StacksDraft.Perfect.IsPerfectModule`, for `f.toAlgebra`), and let `L` be a complex of `A`-modules whose class in `D(A)` is isomorphic to `RHom_R(A, R)`, the value of `Dualizing.derivedHom f` at `R` placed in degree zero. Then `Dualizing.derivedHom f` is isomorphic to the derived change-of-rings tensor product `(canonicalDerivedTensorChangeOfRings f L).F` of Tag 06Y6. Modules are in the universe of the rings.

The proof chains three isomorphisms: `Dualizing.exists_derivedHom_iso_derivedTensor` writes `derivedHom f` as derived tensoring with a differential graded bimodule `M` whose component complex has class `RHom_R(A, R)`; `Dualizing.nonempty_derivedTensorBimoduleFunctor_iso_canonical` turns this into the derived change-of-rings tensor product with that complex; and `Dualizing.InvertibleKernel.derivedTensorIsoOfDerivedIso` (Tag 0BYK) replaces that complex by `L`.

The module docstring also announces a version of this isomorphism built as data at a canonical tensor factor; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZE](https://stacks.math.columbia.edu/tag/0BZE) | `nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect` | in the derived change-of-rings shape of Tag 06Y6, at module universe equal to the ring universe, with no carried hypothesis |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityBundlePerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Dualizing.canonicalDGAResolution`, `Dualizing.canonicalDerivedHomTensorComplex`, `Dualizing.canonicalDerivedHomTensorComplexClassIso`, `Dualizing.canonicalTateResolution`, `Dualizing.derivedHomIsoCanonicalDerivedTensorOfPerfect`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
