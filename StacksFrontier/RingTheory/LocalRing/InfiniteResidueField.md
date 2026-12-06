# A flat local extension with infinite residue field

Module `StacksFrontier.RingTheory.LocalRing.InfiniteResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsLocalRing.exists_flat_isNoetherianRing_infinite_residueField`: a Noetherian local ring A has a flat A-algebra B, in the same universe, which is a Noetherian local ring with local structure map, whose maximal ideal is the extension of the maximal ideal 𝔪 of A, and whose residue field is infinite.

The proof takes B = A[t] localized at the prime 𝔪A[t]. Flatness is the composite of the flat maps A → A[t] → B, and the maximal ideal of a localization at a prime is the extension of that prime. The residues of the powers tⁿ are pairwise distinct: tⁿ − tᵐ with n ≠ m has coefficient 1 in degree n, so it does not lie in 𝔪A[t], which is the preimage of the maximal ideal of B.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalRing/InfiniteResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
