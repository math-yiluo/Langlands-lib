# Modules over an algebra in degree zero and their derived category

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `S` an `R`-algebra, with one common universe for rings, algebras and modules. The construction `DifferentialGradedAlgebra.degreeZero R S` places all of `S` in degree zero with zero differential. For an algebra `A` equipped with `IsOppositeAlgebra R S A`, the ring isomorphism `oppositeEquiv : A ≃+* Sᵐᵒᵖ` reads right `S`-modules as left `A`-modules. Commutative `S` can be used as `A` itself (`instIsOppositeAlgebraSelf`); the module docstring also names `A = Sᵐᵒᵖ` as an instance, but that instance is not in this file.

- `DifferentialGradedModule.degreeZeroComponentFunctor` sends a right differential graded module over `degreeZero R S` to the cochain complex of its homogeneous components, with their induced `A`-actions. Since the algebra has degree zero and differential zero, the module differential is `A`-linear.
- `degreeZeroTotalFunctor` sends a complex of `A`-modules back by taking the direct sum of its terms, with the differential assembled from the component maps. The component inclusions and the graded direct-sum decomposition give the inverse comparisons in `degreeZeroEquivalence`. The isomorphism `degreeZeroTotalForgetIso` compares the underlying `R`-complex with the original complex by restriction of scalars.
- `degreeZeroComplexMap_quasiIso_iff` compares quasi-isomorphisms with those of the underlying complex. The localization comparison then gives, assuming `HasDerivedCategory (ModuleCat A)`, `degreeZeroDerivedEquivalence` between the derived category of differential graded modules over `degreeZero R S` and the derived category of `A`-modules. The isomorphism `degreeZeroDerivedFactorization` identifies its inverse through localization with the total direct-sum functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 60 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedAlgebra.IsOppositeAlgebra.opSelf`, `DifferentialGradedAlgebra.instIsOppositeAlgebraOp`, `DifferentialGradedAlgebra.oppositeEquiv_symm_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
