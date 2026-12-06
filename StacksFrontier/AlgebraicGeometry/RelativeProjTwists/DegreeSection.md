# Homogeneous elements as sections of Proj twists

Module `StacksFrontier.AlgebraicGeometry.RelativeProjTwists.DegreeSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒮 : ℕ → σ` be a grading of a commutative ring S. A homogeneous element a of degree n lies in degree zero of the n-th shift of the graded ring (`mem_twistGrading_zero`), so it gives a global section `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒮 n a` of the n-th twist on Proj S; that section is defined in an imported file. Theorem `degreeSection_apply` computes its value at a projective prime as the fraction a/1. The theorem `degreeSection_stalk` identifies the germ with the same fraction in the degree-zero part of the localized shift, under the stalk equivalence for the associated module sheaf. Both are the value and germ formulas for degree-zero global sections of an associated module sheaf, applied to the shifted ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjTwists/DegreeSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
