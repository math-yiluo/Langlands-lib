# Coproduct preservation by derived Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R in a universe u, `DifferentialGradedModule.isWeakTriangulatedGenerator_q_regularModule` proves that the class of A weakly generates D(A): if all maps from its shifts to X vanish, X is zero. The proof applies the dévissage `property_of_coproducts_of_two_out_of_three_of_shifts` (Tag 0FQE) to the objects having only zero maps to the shifts of X: they are closed under coproducts and two-out-of-three and contain every A[k], so they contain X, and the identity of X is zero.

For a DG (A,B)-bimodule N, `DifferentialGraded.Bimodule.preservesColimitsOfShape_discrete_derivedHomFunctor` shows that RHom(N,−) preserves coproducts indexed by types in `Type u`. The theorem assumes compactness (the library's `StacksIsCompactObject`) of the class of A in D(A) and of its image under − ⊗ᴸ_A N in D(B). The tensor–Hom adjunction reduces preservation to the compact weak-generator criterion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
