# The second-centre factorization condition for blowups

Module `StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SecondCentreFactorization` is a proposition about a quasi-compact, quasi-separated scheme `Y`, a centre `I` on it, and a second centre `Z'` on the blowup of `I`. Both closed immersions defining the centres are required to be finitely presented.

The condition asks for a positive integer `d` and a finite-type ideal sheaf `J ≤ Iᵈ` on `Y`. Off the union of the support of `I` and the image of the support of `Z'`, the stalks of `J` and `Iᵈ` must agree. On the first blowup the inverse image ideal of `J` must equal `Eᵈ Z'`, where `E` is the exceptional ideal. The condition is quantified over all such bases and centres.

This gives the form of the input for expressing two successive blowups as one. The file defines the condition but does not prove existence of a factorization or composition of admissible blowups.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Blowup.IsAdmissibleBlowup.comp`, `Stacks.Blowup.IsAdmissibleBlowup.comp_of_secondCentreIdeal`, `Stacks.Blowup.exists_iso_blowUp_of_comap_eq`, `Stacks.Blowup.finitePresentation_subschemeι_iff`, `Stacks.Blowup.notMem_supportSet_of_secondCentreFactorization`, `Stacks.Blowup.support_pow_of_pos`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
