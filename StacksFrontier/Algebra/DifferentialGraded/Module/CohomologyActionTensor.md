# The cocycle action as a derived tensor map

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CohomologyActionTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A,B` be differential graded algebras over a commutative ring `R` and `N` a differential graded `(A,B)`-bimodule, with a common universe. For a degree-`k` cocycle `a` of `A`, the lemma `DifferentialGraded.Bimodule.tensorCompFunctor_map_regularCocycleHom` identifies the tensor of left multiplication `A → A[k]` with the cocycle action `N → N[k]`, through the unit and shifted unit identifications. The computation on `b ⊗ y` reduces to `a(by)=(ab)y` by the universal property of the relative tensor product.

For a module whose image in the homotopy category is left orthogonal to the acyclic modules, `derivedTensorIsoOfLeftOrthogonal` identifies derived tensor with a chosen model of ordinary tensor via the tensor counit. The lemma `derivedTensorIsoOfLeftOrthogonal_hom_naturality` carries a commuting ordinary tensor square to the corresponding derived square. The regular module and its shifts have the required orthogonality, so `derivedTensorFunctor_map_regularCocycleHom` and `derivedTensorFunctor_map_cohomologyToDerivedCategory` give the comparison on a cocycle and on its cohomology class.

Consequently `bijective_cohomologyEndomorphismComparison_iff` identifies bijectivity of `Hᵏ(A) → Hom_{D(B)}(N,N[k])` with bijectivity of the derived tensor functor on maps from the regular module to its degree-`k` shift. It uses the known bijection `Hᵏ(A) ≃ Hom_{D(A)}(A,A[k])` and transports through the unit isomorphisms. The version `bijective_cohomologyEndomorphismComparison_iff_shift` reads the shift in the triangulated structure rather than as the image of the shifted module. This is a criterion for the hypothesis of Tag 09R9, not a proof of full faithfulness on the entire derived category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CohomologyActionTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
