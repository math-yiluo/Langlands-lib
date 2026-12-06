# Quasi-finite ascent of formal-fibre properties

Module `StacksFrontier.RingTheory.FormalFibres.RingMapProperty.QuasiFiniteFormalFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A property of maps from fields ascends along quasi-finite maps on formal fibres when it is stable under finitely generated field extension and is detected on prime localisations.

`RingMapProperty` packages a predicate on commutative-ring homomorphisms with invariance under source and target isomorphisms. `RingMapProperty.Holds` evaluates it after lifting the rings to the required universes. For a local ring, `FormalFibersHave` tests P on the residue-field maps into all fibres of its maximal-ideal completion. `IsPRing` requires Noetherianity and this condition for every prime localisation. `FormalFibersHaveAt` and `IsPRingAt` use the lifted interpretation.

`RingMapProperty.geometricallyRegular` tests geometric regularity for every field presentation of the source ring. For an actual field map, `RingMapProperty.geometricallyRegular_holds_iff` recovers `Algebra.StacksIsGeometricallyRegular` in the original universes. The proof uses `Stacks.FormalFibres.geometricallyRegular_tensorProduct`, which shrinks essentially finite type test fields to the base field’s universe.

`quasiFinite_preserves_formalFiberProperty` takes a finite type algebra S over a Noetherian ring R, with S Noetherian, primes q′ ≤ p′ in S and quasi-finiteness at p′. Writing q ≤ p for the contractions, the first clause transfers P from the fibre at q of the completion map of Rₚ to the fibre at q′ of the completion map of the localisation of S at p′. It also transfers the condition on all formal fibres of the two local rings. When R → S is quasi-finite everywhere, the third clause transfers `IsPRingAt` from R to S.

The proof extends scalars along the residue-field extension at q′. The quasi-finite completion theorem splits the resulting fibre as a product with the desired fibre as a factor. A product projection is localisation at an idempotent, so the property passes to that factor (`Stacks.FormalFibres.property_of_isLocalization`); `Stacks.FormalFibres.isNoetherianRing_tensorProduct_right` supplies the Noetherian hypotheses.

The theorem assumes `hbaseChange`, preservation under essentially finite type field extensions for Noetherian targets and tensor products, and `hlocal`, detection on prime localisations of Noetherian targets. The bundled statement retains the chosen primes and quasi-finiteness instance at p′ even for the global clause.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BIT](https://stacks.math.columbia.edu/tag/0BIT) | `quasiFinite_preserves_formalFiberProperty` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormalFibres/RingMapProperty/QuasiFiniteFormalFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 31 are kept. The 1 left out are not needed by the results for which the extract is made: `RingMapProperty.ulift_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
