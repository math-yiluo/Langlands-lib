# Roofs between K-flat homotopy models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the K-flat subcategory of the homotopy category of module sheaves, `kFlatQuasiIso_hasLeftCalculusOfFractions` proves a left calculus of fractions for its quasi-isomorphisms. It identifies them with the class obtained from the triangulated subcategory of acyclic objects. The theorem `kFlatQ_mapArrow_essSurj` applies the fractions description to show that every derived arrow is isomorphic in the arrow category to the image of an arrow between K-flat models.

The setting is a ringed site with independent object universe, common morphism and section universe, and the indicated sheafification, tensor and derived-category hypotheses. The module docstring announces the exactness of the derived tensor product in each variable; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedTensorFlipObjLifting`, `Stacks.SheafOfModules.derivedTensorObjLifting`, `Stacks.SheafOfModules.exists_commShift_isTriangulated_flip_obj`, `Stacks.SheafOfModules.exists_commShift_isTriangulated_flip_obj_complex`, `Stacks.SheafOfModules.exists_commShift_isTriangulated_obj`, `Stacks.SheafOfModules.exists_commShift_isTriangulated_obj_kFlat`, `Stacks.SheafOfModules.exists_commShift_isTriangulated_of_iso`, `Stacks.SheafOfModules.exists_kFlat_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
