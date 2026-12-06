# The counit formula for derived torsion comparison

Module `StacksFrontier.RingTheory.Dualizing.CompareTorsionFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal of a commutative ring `A`, with modules in universe `max u v`. `compareTorsionFunctors_app_counit` says that for every object `K` of `D(A)`, the component at `K` of the comparison `compareTorsionFunctors` from derived `I`-power torsion `RΓ_I` to local cohomology `RΓ_Z`, followed by the counit of the local-cohomology adjunction, equals the canonical map `derivedPowerTorsionCounit` from `RΓ_I(K)` to `K`, after the identification `powerTorsionComparisonCompInclusionIso`. The proof reads this off the defining data `compareTorsionFunctorsData` of the comparison.

The module docstring also lists the uniqueness of this factorization; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CompareTorsionFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.compareTorsionFunctors_app_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
