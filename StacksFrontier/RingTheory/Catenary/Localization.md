# Catenarity of the prime order

Module `StacksFrontier.RingTheory.Catenary.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `Ring.IsCatenary.isCatenaryOrder` deduces the catenary-order predicate on `Spec R` from ring catenarity. The bound on lengths is inherited unchanged, and two chains of covering relations between the same comparable primes have the same length because both are saturated strict chains. The module docstring announces the comparison of the catenarity predicates in both directions and results on localization; only this one implication is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Catenary/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Catenary.AlgebraicGeometry.catenaryOrder_of_catenarySpace`, `Ring.IsUniversallyCatenary.localization`, `Ring.isCatenary_and_isUniversallyCatenary_of_isLocalization`, `Ring.isCatenary_iff_isCatenarySpace_primeSpectrum`, `Ring.isUniversallyCatenaryNoetherian_iff_isNoetherianRing_and_isUniversallyCatenary`, `Ring.isUniversallyCatenary_iff_isUniversallyCatenary`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
