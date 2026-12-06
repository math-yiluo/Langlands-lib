# The structure sheaf in the quasi-coherent derived category

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DerivedStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If M is a quasi-coherent module on X, `derivedCategoryB_singleFunctor_obj` shows that the derived object with M in degree zero has quasi-coherent cohomology, in any model `HasDerivedCategory.{w}` of D(𝒪_X). Its degree-zero cohomology is isomorphic to M, and the other cohomology sheaves vanish and are quasi-coherent because quasi-coherent modules form a weak Serre subcategory. The definition `derivedStructureSheaf` packages the structure sheaf in degree zero as an object of the full subcategory with quasi-coherent cohomology, at the locally small model of D(𝒪_X).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/DerivedStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
