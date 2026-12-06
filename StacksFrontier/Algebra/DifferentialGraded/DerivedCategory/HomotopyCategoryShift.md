# Shifts and the DG homotopy quotient functor

Module `StacksFrontier.Algebra.DifferentialGraded.DerivedCategory.HomotopyCategoryShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra A over a commutative ring R, let Q = `DifferentialGradedModule.toHomotopyCategory A`. For any right differential graded module X and n ∈ ℤ, `toHomotopyCategory_obj_shift` gives the equality (QX)[n] = Q(X[n]). The forward component of the commuting-shift isomorphism has direction Q(X[n]) → (QX)[n], and `toHomotopyCategory_commShiftIso_hom_app` identifies it with transport along the symmetric equality (`eqToHom`). Both equalities follow by unfolding the shift induced on the quotient. The module docstring also lists the inverse components, the shift of the class of a homomorphism and the comparisons M[a][b] ≅ M for a + b = 0; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/DerivedCategory/HomotopyCategoryShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.toHomotopyCategory_commShiftIso_inv_app`, `DifferentialGradedModule.toHomotopyCategory_map_shiftFunctorCompIsoId_hom_app`, `DifferentialGradedModule.toHomotopyCategory_map_shiftFunctorCompIsoId_inv_app`, `DifferentialGradedModule.toHomotopyCategory_obj_shift_shift`, `DifferentialGradedModule.toHomotopyCategory_shiftFunctorCompIsoId_hom_app`, `DifferentialGradedModule.toHomotopyCategory_shiftFunctorCompIsoId_inv_app`, `DifferentialGradedModule.toHomotopyCategory_shiftFunctor_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
