# A projective-space embedding for a finitely generated affine blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.AffineBlowUpProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal `K` of a commutative ring `R`, `exists_isClosedImmersion_projectiveSpaceOver_succ` supplies a closed immersion `i` of the affine blowup into `ℙ^(m+1)` over `Spec R` whose composite with the structure morphism is `toSpec K`. A finite generating family, padded by two zeros so that the dimension is positive, presents the Rees algebra as a graded quotient of a polynomial ring. `polynomialComparison_inv_over` says that the comparison `ℙⁿ_R ≅ Proj R[T₀, …, Tₙ]` matches the two structure morphisms to `Spec R`. `exists_isClosedImmersion_projectiveSpaceOver_succ_blowUpToBase` transports this embedding to the blowup of the ideal sheaf attached to `K`, along their isomorphism over `Spec R`. The module docstring also announces that both blowup morphisms are H-projective; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AffineBlowUpProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.isProjectiveMorphism_blowUpToBase_ofIdealTop`, `Stacks.Blowup.isProjectiveMorphism_toSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
