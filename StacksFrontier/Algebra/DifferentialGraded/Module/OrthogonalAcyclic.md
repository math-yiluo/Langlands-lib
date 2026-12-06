# Distinguished triangles and left orthogonality

Module `StacksFrontier.Algebra.DifferentialGraded.Module.OrthogonalAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the admissible-sequence pretriangulation of the homotopy category of right DG A-modules over a commutative base, `DifferentialGradedModule.mem_distTriang_of_isDistinguishedTriangle` converts the predicate `IsDistinguishedTriangle` to membership in the distinguished triangles. This makes the triangle of an admissible short exact sequence distinguished by `associatedTriangle_mem_distTriang`. Also `leftOrthogonal_acyclic_of_iso` transfers Hom vanishing into acyclic objects along an isomorphism of DG modules by applying the homotopy quotient. The broader closure and right-orthogonality statements in the module docstring are not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/OrthogonalAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 3 are kept. The 9 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.leftOrthogonal_acyclic_of_isAdmissibleShortExact`, `DifferentialGradedModule.leftOrthogonal_acyclic_quotient_of_isAdmissibleShortExact`, `DifferentialGradedModule.leftOrthogonal_acyclic_sigma`, `DifferentialGradedModule.leftOrthogonal_acyclic_stage_of_admissibleFiltration`, `DifferentialGradedModule.rightOrthogonal_acyclic_of_isAdmissibleShortExact`, `DifferentialGradedModule.rightOrthogonal_acyclic_of_iso`, `DifferentialGradedModule.rightOrthogonal_acyclic_pi`, `DifferentialGradedModule.rightOrthogonal_acyclic_stage_of_admissibleFiltration`, `DifferentialGradedModule.rightOrthogonal_acyclic_sub_of_isAdmissibleShortExact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
