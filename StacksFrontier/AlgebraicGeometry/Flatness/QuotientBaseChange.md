# Base change of a quotient immersion

Module `StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring map φ : R → A and an ideal I of R, `Stacks.Flatness.isPushout_quotient` proves that A/IA is the pushout of R → A and R → R/I. A compatible cocone kills the image of I, hence kills its generated ideal IA and factors uniquely through the quotient. `Stacks.Flatness.isPullback_SpecMap_quotient` applies Spec to obtain Spec(A/IA) as the pullback of Spec(R/I) along Spec A → Spec R. There is no flatness or nilpotence requirement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/QuotientBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
