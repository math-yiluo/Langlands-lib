# Invertibility of a natural transformation on bounded-below complexes

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let η : H₁ ⟶ H₂ be a shift-compatible transformation between triangulated functors `D(C) ⥤ D(D)` of derived categories, each carrying `D^{≥m}` into `D^{≥m}` for every `m`. If η is invertible on the cohomology objects of a bounded-below object K, each placed in degree zero, then `CategoryTheory.NatTrans.isIso_app_of_isGE` (an alias of `CategoryTheory.NatTrans.DerivedTarget.isIso_app_of_isGE`) proves invertibility at K itself.

For a bounded window, `CategoryTheory.ObjectProperty.prop_of_isGE_of_isLE` shows that a strictly full triangulated subcategory containing each cohomology object placed in degree zero contains K; it uses induction on the width with truncation triangles, shift stability (`prop_singleFunctor_obj`, `prop_of_isGE_of_isLE_self`) and closure under extensions. Applied to the objects where η is invertible, it gives `DerivedTarget.isIso_app_of_isGE_of_isLE`. For K in `D^{≥a}` and a degree q ≥ a, truncate just above q: η is invertible at the lower truncation `τ^{<q+1}K` by the bounded case, while the upper truncation and its images under H₁ and H₂ have no cohomology below q+1. So the truncation map and its images under H₁ and H₂ are isomorphisms on H^q (`DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃`; the dual statement for the second morphism is `isIso_homologyMap_mor₂_of_isLE₁`), and naturality makes η invertible on H^q at K. Below a both sides vanish, and invertibility on every H^q detects invertibility in the derived category.

The module docstring also lists a statement for η at an object placed in a single degree and a copy of the bounded case outside the namespace `DerivedTarget`; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowNaturalTransformations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.NatTrans.isIso_app_of_isGE_of_isLE`, `CategoryTheory.NatTrans.isIso_app_singleFunctor_obj`, `CategoryTheory.NatTrans.isIso_homologyMap_app_of_isIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
