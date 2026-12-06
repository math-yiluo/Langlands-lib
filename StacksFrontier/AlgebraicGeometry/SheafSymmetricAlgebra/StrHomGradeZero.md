# The structure map onto degree zero of a section ring

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.StrHomGradeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If multiplying the unit by a function identifies base sections with degree-zero sections of a sheaf graded algebra, then every element of grading zero in the section ring comes from the structure map (`exists_strHom_eq_of_mem_grading_zero`). When all nonzero base functions are units, each nonzero degree-zero element is therefore a unit in the section ring (`isUnit_coe_of_ne_zero`).

For the sheaf symmetric algebra equipped with its quasi-coherent graded data, multiplication by its unit has the required bijectivity (`bijective_smul_one`). This follows from the identification of degree zero with the structure sheaf and compatibility of that identification with the unit.

The module docstring also announces injectivity of the structure map, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/StrHomGradeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.strHom_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
