# Restriction of the structure sheaf on the complement

Module `StacksFrontier.RingTheory.LocalCohomology.VanishingTFAE.ComplementSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be a finitely generated ideal of a commutative ring A and U the complement of V(I) in Spec A. `complementTildeRingIsoUnit` identifies the restriction to U of the sheaf associated to A with the unit module of the structure sheaf of U.

`restrictionToComplement_ring_apply`: given localization triangle data `D` for A and I, the restriction map `restrictionToComplement` of the low-degree sequence, taken for M = A with the unit module and this identification, sends a ∈ A to `complementTopScalars I a`, its image in Γ(U, 𝒪_U). The proof computes the value at 1, the unit of the sections ring, and extends by A-linearity.

The module docstring also announces that H¹ of A with support in V(I) vanishes exactly when A → Γ(U, 𝒪_U) is surjective; that equivalence is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/VanishingTFAE/ComplementSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.isZero_localCohomologyModule_one_iff_surjective`, `Stacks.LocalCohomology.isZero_localCohomologyModule_one_iff_surjective_appTop`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
