# Ampleness from degree-one affine nonvanishing opens

Module `StacksFrontier.AlgebraicGeometry.ProjAmple.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a quasi-compact scheme, `isAmple_of_forall_exists_affine_nonvanishingOpen` proves ampleness of an invertible module L if every point lies in an affine nonvanishing open of a section of L itself. The statement uses both sheaf invertibility interfaces for L. The degree-one comparison identifies each such section with one of the first tensor power, so the positive-power criterion for ampleness applies.

`isAmple_twistingModule_one` applies this on Proj of a graded ring: assume quasi-compactness, invertibility of the first twist, and that every point lies in a standard open of a homogeneous element of degree one. Its corresponding homogeneous section has that standard open as its nonvanishing locus, which is affine. The module docstring also announces that `𝒪(1)` is ample on `ℙⁿ_R` for every commutative ring `R`, with related results over a polynomial ring; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjAmple/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ProjAmple.compactSpace_proj_polyGrading`, `Stacks.ProjAmple.exists_isAmple_proj_polyGrading`, `Stacks.ProjAmple.exists_mem_basicOpen_degreeOne_polyGrading`, `Stacks.ProjAmple.exists_sections_mem_nonvanishingOpen_le_polyGrading`, `Stacks.ProjAmple.isAmple_twistingModule_one_polyGrading`, `Stacks.ProjAmple.isInvertible_twistingModule_one_polyGrading`, `Stacks.ProjAmple.quasiSeparatedSpace_proj_polyGrading`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
