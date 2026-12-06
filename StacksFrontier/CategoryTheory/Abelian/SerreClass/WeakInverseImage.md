# Inverse image of a weak Serre class

Module `StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a class `P` of objects of an abelian category `D` and a functor `F : C ⥤ D` from an abelian category `C`, `P.inverseImage F` holds of the objects whose images lie in `P`. The instances `isClosedUnderKernels_inverseImage` and `isClosedUnderCokernels_inverseImage` pull back closure under kernels (resp. cokernels) when `P` is closed under isomorphisms and `F` preserves zero morphisms and finite limits (resp. finite colimits); the kernel and cokernel comparison isomorphisms of `F` transfer membership.

With both exactness conditions, the instance `isWeakSerreClass_inverseImage` pulls back a weak Serre class (Stacks, Tag 0754), combining those closures with Mathlib's instances for zero, isomorphism and extension closure. `isWeakSerreClass_of_iff` gives the same for a class `P` on `C` with `P A ↔ Q (F.obj A)` for every `A` and `Q` a weak Serre class.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/SerreClass/WeakInverseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
