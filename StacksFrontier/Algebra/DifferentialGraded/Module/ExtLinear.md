# Base-ring linearity of dg module morphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ExtLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra A over a commutative ring R, `DifferentialGradedModule.Hom.smul` multiplies the underlying map of a differential graded module homomorphism pointwise by an element of R. The actions of R and the opposite algebra commute, so this still preserves the right action. Linearity of the differential and the grading submodules supply the other compatibility checks. The scalar action makes the morphism groups R-modules (`instModuleHom`), bilinearly for composition, so the category of right DG A-modules is R-linear (`DifferentialGradedModule.instLinear`).

Scaling a homotopy gives a homotopy between the scaled maps, as is recorded by `Homotopy.smul` and `homotopyRel_smul`. The quotient construction therefore gives `instLinearHomotopyCategory`: the homotopy category K(A) is R-linear. The module docstring also describes the R-linear structure on the derived category and on Ext; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ExtLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.derivedCategoryQ_map_smul`, `DifferentialGradedModule.derived_comp_smul`, `DifferentialGradedModule.derived_smul_comp`, `DifferentialGradedModule.instLinearDerivedCategory`, `DifferentialGradedModule.instLinearDerivedCategoryQ`, `DifferentialGradedModule.instLinearToHomotopyCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
