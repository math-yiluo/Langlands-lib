# Finite-type sheaves of algebras

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeSubalgebra.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-algebra sheaf A, `AlgebraSheaf.IsFiniteType` means that the structural map 𝒪_X(U) → A(U) is of finite type for every affine open U ⊆ X. `isFiniteType_of_iso` preserves the condition under an isomorphism of algebra sheaves: on each affine open the structural map of the target is the old structural map followed by a ring isomorphism, and finite type is preserved by the resulting surjective composition. This is finite type as an algebra, not as a module. The category of finite-type quasi-coherent subalgebras, its diagram and cocone, the coproducts and the filteredness results listed in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebra/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.FiniteTypeSubalgebra`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.finiteTypeSubalgebraCocone`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.finiteTypeSubalgebraCocone_pt`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.finiteTypeSubalgebraCocone_ι_app`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.finiteTypeSubalgebraDiagram`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.finiteTypeSubalgebraDiagram_obj`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.hasBinaryCoproducts`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.isFilteredOrEmpty_of_exists_join`, `Stacks.AlgebraicGeometry.FiniteTypeSubalgebras.isFiltered_of_exists_join`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
