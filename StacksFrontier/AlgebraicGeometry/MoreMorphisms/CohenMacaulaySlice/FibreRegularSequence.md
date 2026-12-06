# Lifting a maximal regular sequence from a Cohen–Macaulay fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.FibreRegularSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.exists_lift_fibre_isRegular_of_isCohenMacaulayLocalRing`: let `f : X ⟶ S` be a morphism and `x : X`; suppose the fibres of `f` are locally Noetherian and the local ring of the fibre through x is Cohen–Macaulay. A regular sequence of length equal to the dimension of that local ring exists, since depth equals dimension. The fibre-inclusion map on local rings is surjective, so its elements lift to germs on the source at x. The lifted germs are asserted to be regular after mapping to the fibre; regularity on the source itself is not asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/FibreRegularSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
