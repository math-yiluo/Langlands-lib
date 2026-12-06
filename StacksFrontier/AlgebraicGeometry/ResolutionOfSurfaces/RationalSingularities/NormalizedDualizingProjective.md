# The relative dualizing complex of the maximal-ideal blowup

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational surface singularity situation and a supplied dualizing module ω_A, `isDualizingComplex_relativeDualizingComplex_blowUp` proves that f^!ω_A is a dualizing complex on the maximal-ideal blowup. This concerns the complex; concentration in degree zero is not asserted. The module docstring also announces the normalized dualizing module of the blowup, the reduction for an H-projective modification and the H-projectivity of the blowup; these results are not in the file.

The blowup morphism factors through a closed immersion into a projective space ℙ^{m+1}_A. `isDualizingComplex_relativeDualizingComplex_of_comp`: if f = i ≫ p with i a closed immersion and p quasi-compact quasi-separated from a quasi-compact locally Noetherian P, and p^!ω_A is a bounded-below dualizing complex, then f^!ω_A is dualizing. On ℙ^{m+1}_A over a Noetherian A, the formulas p^!(K) ≅ Lp^*K ⊗ᴸ p^!(𝒪) ([Stacks, Tag 0A9U]) and p^!(𝒪) ≅ 𝒪(-m-2)[m+1] ([Stacks, Tag 0A9W]) give p^!ω_A ≅ (p^*ω_A ⊗ 𝒪(-m-2))[m+1], which is dualizing (`isDualizingComplex_twistedInverseImage_projectiveSpaceOver_of_isos`). The second formula is `exists_twistedInverseImage_derivedStructureSheaf_iso_shift`; the first is `nonempty_twistedInverseImage_iso_tensor_of_hasRightDual`, given that compact objects of D_QCoh(𝒪_{Spec A}) have right duals. The resulting complex is dualizing by the affine chart calculation. Composition of twisted inverse images and preservation of dualizing complexes by the closed-immersion right adjoint then yield the result on the blowup.

Intermediate versions take the projective-space dualizing complexes (`isDualizingComplex_relativeDualizingComplex_rationalSingularitySituationBlowUp`), the two formulas (`isDualizingComplex_relativeDualizingComplex_blowUp_of_projectiveSpace`) or the right duals of compact objects (`isDualizingComplex_relativeDualizingComplex_blowUp_of_hasRightDual`) as inputs; the last theorem supplies them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.dualizingNormalizationBlowUp`, `AlgebraicGeometry.RationalSingularitySituation.isDualizingComplex_relativeDualizingComplex_of_isProjectiveMorphism`, `AlgebraicGeometry.RationalSingularitySituation.isProjectiveMorphism_f_rationalSingularitySituationBlowUp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
