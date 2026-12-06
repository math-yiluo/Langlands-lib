# Pullback of the nonvanishing locus of a global section

Module `StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `i : X → Y` of schemes, a module sheaf M on Y, and `s ∈ Γ(Y, M)`, `Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections` identifies `i⁻¹Y_s` with the nonvanishing locus of `i^*s` in X. The locus uses the image of the section in the residue-field fiber, not mere nonzero value in the stalk. `pullbackGlobalSections_eq_pullbackGlobalSection` identifies the two pullback operations: the one using the adjunction unit followed by restriction along `i⁻¹(Y) = X` agrees with the unit alone, since the restriction is an identity. The result then applies the nonvanishing-locus pullback theorem to that unit image; no invertibility of M is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingPullback/GlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
