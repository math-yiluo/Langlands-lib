# A degree-one chart of the blowup

Module `StacksFrontier.AlgebraicGeometry.AffineBlowupLift.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf on X, an affine open U and a section a of the ideal there, `chartToBlowUp` maps the standard open D₊(a) of the Proj of the local Rees algebra to the blowup, using the degree-one element represented by a. `chartToBlowUp_blowUpToBase` shows that the composite with the blowup map is the structure map of the chart to U followed by the inclusion U ⟶ X. This follows from commutativity of the relative Proj chart square. The module docstring announces a morphism Spec B ⟶ Bl_I(X) over X for an algebra B in which a becomes a nonzerodivisor generating the extended ideal, with its compatibility over X; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBlowupLift/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AffineBlowupLift.toBlowUp`, `Stacks.AlgebraicGeometry.AffineBlowupLift.toBlowUp_blowUpToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
