# A sign automorphism for shifts

Module `StacksFrontier.Homology.HomComplex.ShiftHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines `CochainComplex.HomComplex.negOnePowLinearEquiv R V k`: for a commutative ring `R`, an `R`-module `V` and an integer `k`, the `R`-linear automorphism `x ↦ (−1)^k • x` of `V`, with `(−1)^k = k.negOnePow` as a unit of `ℤ`. Its inverse is the same map, since that unit squares to one.

The module docstring describes the shift isomorphism `Hom^•(M, K)[a − b] ≅ Hom^•(M[b], K[a])` (Tag 0FNN) and its sign formula; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/ShiftHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `CochainComplex.HomComplex.homComplexShiftIso`, `CochainComplex.HomComplex.reindexEquiv`, `CochainComplex.HomComplex.reindexEquiv_apply`, `CochainComplex.HomComplex.reindexEquiv_delta`, `CochainComplex.HomComplex.shiftedIso`, `CochainComplex.HomComplex.signedReindexEquiv`, `CochainComplex.HomComplex.signedReindexEquiv_XIsoOfEq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
