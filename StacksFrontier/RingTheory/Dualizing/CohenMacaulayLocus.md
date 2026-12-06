# Cohomological concentration over a Cohen–Macaulay local ring

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_homology_concentrated_of_isMaximalCohenMacaulay_self`: let `A` be a Noetherian local ring that is maximal Cohen–Macaulay as a module over itself, and `K` a dualizing complex in `D(A)` (modules in universe `max u v`). Then there is an integer `d` with `H^i(K) = 0` for all `i ≠ d`. The proof chooses a normalizing shift `K⟦−m⟧`, applies the Ext concentration criterion `isCohenMacaulay_iff_ext_concentrated` to the lifted regular module `ULift A`, identifies that Ext with cohomology by `extULiftRingLinearEquiv`, and moves the vanishing back through the shift with `isZero_homology_shift_iff` (for `m + i = j`, `H^i(K⟦m⟧) = 0` iff `H^j(K) = 0`).

`isCohenMacaulayAtMaximalIdeal_self_iff_isMaximalCohenMacaulay` says that for a local ring over itself the two Cohen–Macaulay conditions agree, since the dimension of the support is the Krull dimension.

The module docstring announces that the Cohen–Macaulay locus is open and dense (Tag 0EHT) together with the localization lemmas behind it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `Dualizing.dense_of_minimalPrimes_subset`, `Dualizing.dense_setOf_isMaximalCohenMacaulay`, `Dualizing.extendScalarsCarrierAddEquiv`, `Dualizing.homologyDerivedExtensionScalarsIso`, `Dualizing.isMaximalCohenMacaulay_localizationAtPrime_iff_notMem_support`, `Dualizing.isOpen_and_dense_setOf_isCohenMacaulayLocalRingPropForm`, `Dualizing.isOpen_and_dense_setOf_isMaximalCohenMacaulay_of_isDualizingComplex`, `Dualizing.isOpen_setOf_isMaximalCohenMacaulay_of_isDualizingComplex`, `Dualizing.isZero_homology_localizationAtPrime_iff_notMem_support`, `Dualizing.subsingleton_extendScalars_localizationAtPrime_iff_notMem_support`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
