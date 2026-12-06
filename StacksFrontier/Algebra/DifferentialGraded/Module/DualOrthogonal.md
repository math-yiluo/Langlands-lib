# Right orthogonality of shifts of the character dual

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DualOrthogonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring, and A^∨ = `dualRegularModule A` the graded ℚ/ℤ-character dual of the left regular module. For an acyclic right DG A-module N and any k ∈ ℤ, every DG map f : N → A^∨[k] is null-homotopic (`DifferentialGradedModule.homotopic_zero_of_acyclic_hom_dualShift`). Thus the image of A^∨[k] in the homotopy category K(A) is right orthogonal to the acyclic objects (`DifferentialGradedModule.rightOrthogonal_acyclic_shift_dualRegularModule`). The file also proves `d_gradedProjection_eq_zero`: the graded components of a cocycle are cocycles.

The map is determined by λ(x) = f(x)(1), since f(x)(a) = λ(xa). The character λ vanishes on the homogeneous pieces of N of degree other than −k, and it vanishes on all cocycles by acyclicity and the compatibility of the differential with graded projections. Exactness of character duality (ℚ/ℤ is injective) gives a primitive ν with ν ∘ d_N = λ; projecting to degree 1 − k makes ν supported there. The null-homotopy is x ↦ (a ↦ ν(xa)); its degree and the sign in the shifted differential are checked on homogeneous elements.

R, A and N live in one universe. The module docstring also lists the form of the orthogonality stated with the shift functor of the homotopy category; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DualOrthogonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 34 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.dualVal_dualMk`, `DifferentialGradedModule.rightOrthogonal_acyclic_shiftFunctor_dualRegularModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
