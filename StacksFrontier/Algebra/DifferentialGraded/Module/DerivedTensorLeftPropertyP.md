# When ordinary tensor computes derived tensor

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be differential graded algebras over a commutative ring R, and N a differential graded (A, B)-bimodule, all in one universe. `DifferentialGraded.Bimodule.TensorPreservesQuasiIso N` says that f ⊗_A 1_N is a quasi-isomorphism whenever f is one between right DG A-modules.

Under this hypothesis, `tensorFunctorToDerivedCategory_isInvertedBy_of_preservesQuasiIso` proves that ordinary tensor followed by localization inverts the quasi-isomorphisms in K(A). A morphism in K(A) is represented by a DG map g, and `isIso_q_map_tensorHomotopyFunctor_map` shows, through the comparison between tensoring on DG modules and on homotopy classes, that the image of g becomes invertible after localization when g ⊗ 1_N is a quasi-isomorphism. The left derived functor universal property then makes the counit invertible (`isIso_derivedTensorFunctorCounit_of_preservesQuasiIso`).

`derivedTensorIsoOfPreservesQuasiIso` is the isomorphism Q_A ⋙ (− ⊗ᴸ_A N) ≅ (− ⊗_A N) ⋙ Q_B of functors K(A) ⥤ D(B) given by the counit. Its docstring calls it an isomorphism of functors D(A) ⥤ D(B). Inversion after localization is also a sufficient hypothesis on its own (`isIso_derivedTensorFunctorCounit_of_inverts`). The module docstring also describes property (P) on the left and the resulting statement of Tag 0GZ2; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorLeftPropertyP.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.LeftPropertyP`, `DifferentialGraded.Bimodule.LeftPropertyPPreservesQuasiIso`, `DifferentialGraded.Bimodule.derivedTensorIsoOfLeftPropertyP`, `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_leftPropertyP`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
