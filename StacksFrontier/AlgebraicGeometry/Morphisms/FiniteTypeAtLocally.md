# From pointwise finite type to local finite type

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteTypeAtLocally`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`LocallyOfFiniteType.of_forall_finiteTypeAt` proves that a scheme morphism is locally of finite type if `finiteTypeAt f x` holds at every source point x, that is, if every source point has an affine neighbourhood over an affine target open on which the induced ring map is of finite type. It applies the affine-local ring-property criterion: finite type is stable under composition and under composing with the relevant localizations at single elements.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteTypeAtLocally.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
