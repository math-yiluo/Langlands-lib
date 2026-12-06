# Local cohomology on objects with torsion cohomology

Module `StacksFrontier.RingTheory.Dualizing.PowerTorsionComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal (`hI : I.FG`) of a commutative ring `A`. `Dualizing.isIso_localCohomologyAdjunction_counit` states that for every object `K` of `PowerTorsionDerivedCategory A I hI`, the full subcategory of `D(A)` of objects with `I`-power-torsion cohomology, the counit `RΓ_Z(K) → K` of the adjunction `localCohomologyAdjunction A I hI` (Stacks, Tag 0A6R) is an isomorphism. It holds over any ring: the inclusion of a full subcategory is fully faithful, so the counit of its right adjoint is invertible on the subcategory, and the proof is found by instance search.

The module docstring also announces the conservativity of derived functors of exact fully faithful functors and the reduction for Stacks, Tag 0955 to the invertibility of a counit; neither is in the file, which does not compare `D_{I^∞-torsion}(A)` with the derived category of `I`-power-torsion modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/PowerTorsionComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Dualizing.isEquivalence_powerTorsionComparison_of_isIso_counit`, `Dualizing.isIso_counit_app_iff_of_adjunctions`, `Dualizing.isIso_of_comp_eq_id`, `Dualizing.isIso_of_isIso_derivedInclusion_map`, `Dualizing.isIso_of_isIso_mapDerivedCategory_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
