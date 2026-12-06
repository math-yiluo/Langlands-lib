# The admissible-sequence pretriangulated structure for DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Pretriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, `DifferentialGradedModule.exists_pretriangulated_structure` (Tag 09KH) gives a pretriangulated structure on the homotopy category of right DG A-modules, with the shift induced by the signed DG-module shift. Its distinguished triangles are those isomorphic to the triangle of an admissible short exact sequence. `instPretriangulatedHomotopyCategory'` chooses such data, and `distinguishedTriangles_eq` identifies its distinguished class.

The identity followed by the zero map gives the contractible distinguished triangle (`isAdmissibleShortExact_id_zero`). Mapping cones extend morphisms to distinguished triangles (`isDistinguishedTriangle_mappingConeTriangle`) and allow a commuting square to be completed to a morphism of triangles. Rotation uses `isDistinguishedTriangle_mappingConeTriangle_rotate` and `inverseRotatedAssociatedTriangle_iso_invRotate`, which compares the inverse-rotated associated triangle with the inverse rotation in the category of triangles.

Supporting results give additivity of the homotopy quotient and of the shifts (`homotopyRel_add'`, `instAdditiveToHomotopyCategory`, `instAdditiveShiftFunctorHomotopyCategory`) and show that the quotient functor commutes strictly with the shift (`toHomotopyCategory_commShiftIso_hom_app_eq_id` and companions). The chosen structure is not registered as an instance. It uses the admissible-sequence convention for the connecting arrow, which differs by a sign from the other cone convention. The file proves no octahedral axiom.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KH](https://stacks.math.columbia.edu/tag/09KH) | `exists_pretriangulated_structure` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Pretriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.toHomotopyCategory_commShiftIso_hom_app_eq_eqToHom`, `DifferentialGradedModule.toHomotopyCategory_commShiftIso_inv_app_eq_eqToHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
