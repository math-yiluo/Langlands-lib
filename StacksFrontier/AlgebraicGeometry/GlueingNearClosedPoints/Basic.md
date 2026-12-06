# Categories used in gluing near closed points

Module `StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFinitePresentationOver T` is the property of an object of `Over T` that its structure morphism is of finite presentation.

`nestedFullSubcategoryEquivalence A B` is the equivalence between the full subcategory of the full subcategory of A cut out by B and the full subcategory cut out by A ⊓ B. Both functors keep the underlying objects and morphisms, and the unit and counit are identities.

`IsoComma F G`, for functors F : A → C and G : B → C, is the iso-comma model of their categorical fibre product: the full subcategory of the comma category on the objects whose comparison morphism is an isomorphism.

These are categorical definitions only. The category of gluing data near finitely many closed points, its projections and the canonical restriction functor, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.canonicalRestrictionFunctor`, `AlgebraicGeometry.glueingData`, `AlgebraicGeometry.localComponent`, `AlgebraicGeometry.localComponent_comp_canonicalRestrictionFunctor`, `AlgebraicGeometry.openComponent`, `AlgebraicGeometry.openComponent_comp_canonicalRestrictionFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
