# Compactness as preservation of coproducts by Hom

Module `StacksFrontier.CategoryTheory.Triangulated.BrownRepresentabilityShrinkHoms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category `C` with coproducts indexed in its morphism universe `v`, `preservesCoproducts_preadditiveCoyoneda_of_isCompactObject` shows that compactness of `K` in size `v` (`StacksIsCompactObject`) implies `Hom(K, -) : C ⥤ AddCommGrpCat` (`preadditiveCoyoneda.obj (op K)`) preserves the coproduct of every family indexed by a type in `v`. This applies the discrete-diagram preservation criterion for compact objects. The module docstring announces Brown representability for locally small triangulated categories and the existence of right adjoints for functors out of a category with a compact weak generator; none of this is in the file, which holds only this theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/BrownRepresentabilityShrinkHoms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `CategoryTheory.Pretriangulated.isIso_sigmaComparison_preadditiveCoyoneda`, `CategoryTheory.Pretriangulated.isLeftAdjoint_lift_of_compact_generator`, `CategoryTheory.Pretriangulated.isLeftAdjoint_of_compact_generator`, `CategoryTheory.Pretriangulated.isWeakTriangulatedGenerator_obj_of_equivalence`, `CategoryTheory.Pretriangulated.isomorphisms_hasLeftCalculusOfFractions`, `CategoryTheory.Pretriangulated.isomorphisms_isCompatibleWithShift`, `CategoryTheory.Pretriangulated.isomorphisms_isCompatibleWithTriangulation`, `CategoryTheory.Pretriangulated.mem_addSubgroup_of_isColimit`, `CategoryTheory.Pretriangulated.shiftFunctor_additive_of_isLocalization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
