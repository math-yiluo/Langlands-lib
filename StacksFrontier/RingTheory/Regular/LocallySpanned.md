# A local generation criterion for Koszul-regular ideals

Module `StacksFrontier.RingTheory.Regular.LocallySpanned`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a predicate on finite families, `Ideal.IsLocallySpannedBy` asks that at each prime p containing I one can invert a g outside p and generate the extended ideal by a family satisfying the predicate. `Ideal.isKoszulRegular_iff_isLocallySpannedBy` identifies Koszul-regularity of I with this condition for the predicate of Koszul-regular families. The two sides agree by definition. The module docstring also announces the same identification for H₁-regular and quasi-regular ideals; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Regular/LocallySpanned.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Ideal.isH1Regular_iff_isLocallySpannedBy`, `Ideal.isQuasiregularIdeal_iff_isLocallySpannedBy`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
