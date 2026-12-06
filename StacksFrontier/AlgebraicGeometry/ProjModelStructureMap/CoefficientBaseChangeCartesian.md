# Polynomial Proj commutes with coefficient base change

Module `StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring homomorphism `f : R →+* S` between commutative rings of the same universe, `isPullback_projModelToSpec` shows, with no further hypothesis, that the square formed by `projModelMap n f : Proj S[T₀, …, Tₙ] ⟶ Proj R[T₀, …, Tₙ]`, the structure morphisms `projModelToSpec` and `Spec S ⟶ Spec R` is cartesian.

The proof transports the cartesian square of `Proj` of a literal tensor product of graded algebras (`ProjBaseChange.isPullback_map_of_baseChange`) along a graded isomorphism `S ⊗[R] R[T₀, …, Tₙ] ≅ S[T₀, …, Tₙ]`. That isomorphism, `polyBaseChangeGradedHom` with inverse `polyBaseChangeGradedInv`, is `MvPolynomial.algebraTensorAlgEquiv`; it is graded because it carries the scalar extension of each homogeneous piece onto the homogeneous piece of the same degree (`map_baseChange_homogeneousSubmodule`). `irrelevant_le_map_of_gradedRightInverse` supplies the containments of irrelevant ideals, `polyGradedMap_eq_comp_includeRight` factors the coefficient map through the tensor product, and the degree-zero lemmas identify the structure morphisms.

With `R = ULift ℤ` and `fromULiftInt S`, `isPullback_terminal_from_projModel` reads the square over the terminal scheme, and `projModelIso` is the resulting isomorphism from `Proj S[T₀, …, Tₙ]` to `projectiveSpaceOverRing n S`, the base change of the integral model. `projModelIso_hom_structureMorphism` and `projModelIso_hom_toIntegralAtUniverse` say that it is compatible with the structure morphisms to `Spec S` and with the maps to the integral model.

The module docstring calls two results of `ProjModelStructureMap/BaseChange.lean`, the commutation of that square and its cartesianness under a chart hypothesis, already proved; that file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/CoefficientBaseChangeCartesian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
