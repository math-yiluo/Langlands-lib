# Ext from the lifted regular module

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayFromModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A` in universe `u` and an object `ω` of the derived category of `A`-modules in universe `max u v`, `extULiftRingLinearEquiv` is an `A`-linear equivalence `Ext^i_A(A[0], ω) ≃ H^i(ω)` for every integer `i`, where `A[0]` is the universe-lifted regular module `ULift A` placed in degree zero. That module is the monoidal unit, so derived Hom out of it is the identity (`derivedHomULiftRingIso`); combined with the comparison of Ext with the cohomology of derived Hom, this gives the equivalence. No hypothesis on `ω` is needed.

The module docstring announces that a Noetherian ring with a dualizing module is Cohen–Macaulay (Tag 0DW5), with its local form and auxiliary results; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayFromModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Dualizing.isCohenMacaulayAtMaximalIdeal_self_of_homology_concentrated`, `Dualizing.isCohenMacaulayLocalRingPropForm_iff_isCohenMacaulayAtMaximalIdeal`, `Dualizing.isCohenMacaulayRing_of_dualizingModule`, `Dualizing.isZero_homology_derivedExtensionScalars_single`, `Dualizing.localRingDepth_eq_depth_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
