# Factorization of a second blowup centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.SecondCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal sheaf on a quasi-compact quasi-separated scheme Y, and Z′ an ideal sheaf on the blowup b of I, with both centre immersions finitely presented. `secondCentreFactorization` supplies d>0 and a finite-type ideal J ⊆ Iᵈ on Y such that its inverse image under b is Eᵈ·Z′, where E is the exceptional ideal. Its stalks equal those of Iᵈ outside the support of I and the image of the support of Z′. The proof applies `Stacks.Blowup.exists_factorization_blowUp`, whose conclusion is this statement, to the two centres; the result is the predicate `Stacks.Blowup.SecondCentreFactorization`, quantified over all such `Y`, `I` and `Z′`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/SecondCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
