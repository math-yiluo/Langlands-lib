# Normality off a closed-point blowup in the special fibre

Module `StacksFrontier.AlgebraicGeometry.Normalization.PuncturedPreimageBlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Y` be a normal scheme with `g : Y ⟶ Spec B` for a local ring `B`, and `y` a closed point with `g y` the closed point of `Spec B`. `isNormal_complementSpecialFiber_blowUpToBase_vanishingIdeal` proves that the complement of the special fibre of the composite of the blowup of `Y` in the vanishing ideal of `y` with `g` is normal. The open over the punctured spectrum is disjoint from the centre, so the blowup restricts there to an isomorphism. Normality transfers from the corresponding open of `Y`; this does not assert normality on the special fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/PuncturedPreimageBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
