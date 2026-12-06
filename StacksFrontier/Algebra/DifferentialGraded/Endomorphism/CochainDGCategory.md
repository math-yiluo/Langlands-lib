# The DG category of cochain complexes over a commutative ring

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.CochainDGCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `CochainComplex.moduleCatDGCategory` has cochain complexes of R-modules in the universe of R as objects and all degree-n cochains as degree-n morphisms. The differential is the graded commutator δ, composition is componentwise cochain composition, and the identity is the cochain of the identity chain map. The structure reuses the cochain identities for bilinearity, associativity, and δ² = 0.

For g of degree m and f of degree n, `moduleCatDGCategory_leibniz_aux` gives δ(g ∘ f) = δg ∘ f + (−1)ᵐ g ∘ δf. It rewrites the sign action in the cochain composition rule as multiplication by (−1)^{|m|} in R. The homogeneous morphisms need not be cocycles.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/CochainDGCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
