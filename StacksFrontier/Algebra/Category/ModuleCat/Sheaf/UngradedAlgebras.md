# The total ring presheaf of a graded algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedAlgebras`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of module presheaves Pᵢ over a ring presheaf R, indexed by `ι : Type` with decidable equality, `Stacks.directSum` forms their direct sum objectwise. The map `directSumRestrict` restricts each homogeneous summand and is semilinear with respect to restriction in R. The inclusions `inclHom` and the degreewise descent map `directSumDesc` realize the coproduct by `directSumIsColimit`.

When ι is an additive monoid, `Stacks.GradedAlgebra` supplies bilinear maps Pᵢ × Pⱼ → Pᵢ₊ⱼ and a degree-zero unit, with the associative and unit identities. Its total ring `Total` has the objectwise direct sum as additive group; `incl_mul_incl` computes products on homogeneous terms, and `smul_mul_eq` and `mul_smul_eq` show that the product is bilinear over R. Induction on finite sums and naturality of the graded product give `totalRestrictRingHom` and `totalPresheaf`. The ring homomorphism `structureMap` sends r to r • 1 and commutes with restriction by `structureMap_naturality`; its centrality, announced in the module docstring, is not in the file. The map `SheafOfModules.GradedAlgebra.toPresheafGradedAlgebra` forgets the sheaf conditions degreewise. Even for a graded sheaf algebra, the total construction asserts a presheaf of rings, not that the objectwise sum is a sheaf.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedAlgebras.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 55 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.GradedAlgebra.structureMap_commutes`, `Stacks.directSum_sectionRestrict_of`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
