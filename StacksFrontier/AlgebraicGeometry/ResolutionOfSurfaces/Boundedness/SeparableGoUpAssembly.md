# Assembling the finite separable ascent bound

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For domains A and B with B an A-algebra, `IsDominatedByFiniteOverBase A B` asks that every normal modification of Spec B be dominated by a normal modification of Spec B that is finite and surjective over a normal modification of Spec A, in a square over the base spectra. The ascent theorem `isReductionToRationalSingularitiesPossible_of_dominated`, for a finite local map A → B of local domains with A normal, assumes this condition, a trace identity d σ = ∑ⱼ Trace(bⱼ σ) eⱼ valid in all compatible fraction-field models, a uniform bound on the d-torsion of first structure-sheaf cohomology over B, and reduction to rational singularities over A. It then proves reduction to rational singularities over B, in the sense of a uniform cohomology length bound.

The proof compares a normal modification to its dominator by cohomology injectivity (`length_firstCohomology_le_of_isModification`, using `isModification_of_comp`), then applies the finite case over A: the A-length of H¹ of the dominator is at most n times that of the modification over A plus the A-length of its d-torsion. By `length_restrictScalars_torsionBy_le`, restriction of scalars multiplies the length of the torsion submodule by the residue-field extension degree, so the bound is n·N_A + N_T·[κ_B : κ_A].

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
