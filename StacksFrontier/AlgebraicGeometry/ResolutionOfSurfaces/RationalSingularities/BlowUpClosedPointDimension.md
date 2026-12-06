# The dimension of closed-point stalks of the maximal-ideal blowup

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpClosedPointDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a two-dimensional Noetherian local normal domain, the local rings at closed points of its maximal-ideal blowup have dimension two (`ringKrullDim_stalk_blowUp_maximalIdeal_eq_two_of_isClosed`). The upper bound comes from the dimension estimate on the blowup of the residue point, `ringKrullDim_stalk_blowUp_residuePoint_le_two`, which holds at every point and needs only a Noetherian local domain. For the lower bound, properness puts each closed point in the closed fibre. If a fibre component through it is a singleton, a modification criterion (`IsModification.isIso_of_singleton_mem_irreducibleComponents_fiber`) makes the blowup an isomorphism and the stalk has the original dimension. Otherwise, the generic point of that component lies strictly between the generic point of the blowup and the chosen closed point in the specialization order, giving a chain of length two.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpClosedPointDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
