# Exactness of derived tensor with a DG bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorTriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A, B over a commutative ring and a DG (A, B)-bimodule N in the common universe, the total left derived tensor functor − ⊗ᴸ_A N : D(A) ⥤ D(B) commutes with integral shifts and preserves distinguished triangles (`DifferentialGraded.Bimodule.derivedTensorFunctor_commShift`, `derivedTensorFunctor_isTriangulated`). The comparison from derived to ordinary tensor followed by localization commutes with shifts (`derivedTensorFunctorCounit_commShift`). On K(A) the distinguished triangles are those of the admissible-sequence pretriangulated structure, made a local instance. The instances `tensorHomotopyFunctorCommShift'` and `isTriangulated_tensorHomotopyFunctor'` fix the shift compatibility of − ⊗_A N on homotopy categories for which that functor is exact (Tag 09LR).

Every object of K(A) has a quasi-isomorphism to it from an object left orthogonal to acyclics (`DifferentialGradedModule.exists_quasiIso_leftOrthogonal_acyclic_homotopy`). Between two such objects a quasi-isomorphism is already invertible in K(A), so ordinary tensoring followed by localization inverts it (`isIso_tensorFunctorToDerivedCategory_map_of_leftOrthogonal`), and the counit is invertible at every left-orthogonal object (`isIso_derivedTensorFunctorCounit_app_of_leftOrthogonal`). Up to isomorphism of arrows, every derived morphism comes from one between these resolving objects. Complete it to a distinguished triangle in K(A); the third vertex is still left orthogonal (`leftOrthogonal_acyclic_obj₃_of_distTriang`), so the counit identifies its derived tensor image with the exact ordinary tensor construction on all three vertices. No quasi-isomorphism preservation by ordinary tensor on arbitrary modules is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorTriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
