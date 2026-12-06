# Evaluation as a tensor inverse for an invertible sheaf

Module `StacksFrontier.AlgebraicGeometry.InvertibleDual.Evaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings O on a site (C, J) with weak sheafification and `WEqualsLocallyBijective` for abelian groups, `Stacks.SheafOfModules.isInvertible_of_tensorIsoUnit` shows that a sheaf of modules L is invertible, in the sense of `Stacks.SheafOfModules.IsInvertible`, as soon as some A has an isomorphism A ⊗ L ≅ O; the braiding `tensorSheafBraiding` puts the factors in the order that `isInvertible_iff_exists_tensor_iso_unit` expects. This is Tag 0B8K (2) ⟹ (1).

For an invertible module L on a ringed space X (carrier, rings and modules in one universe u), `isIso_evaluation_of_isInvertible` shows that the evaluation pairing L^∨ ⊗ L ⟶ 𝒪_X, with L^∨ the `dualSheaf`, is an isomorphism (Tag 01CT (2)). It is `Invertible.isIso_evaluation` read on the site of opens of X, whose proof makes the dual a left dual of L and needs neither a hypothesis on the stalks of 𝒪_X nor a trivializing cover of L. `evaluationIsoOfIsInvertible` is the resulting isomorphism, whose forward map is the evaluation (`evaluationIsoOfIsInvertible_hom`). `Scheme.isIso_evaluation_of_isInvertible` and `Scheme.evaluationIso` are the same statements on a scheme.

For a morphism of ringed spaces f : X ⟶ Y and sheaves of modules A, B on Y with A ⊗ B ≅ 𝒪_Y, `Stacks.RingedSpace.tensorIsoUnitPullback` gives f^*A ⊗ f^*B ≅ 𝒪_X, assuming that the comparison morphism f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B of Tag 01CD is an isomorphism at (A, B). It composes the inverse of that comparison, the pullback of the pairing, and `pullbackObjUnitToUnit`, which identifies the pullback of the structure sheaf with the structure sheaf.

The canonical isomorphism between two tensor inverses of an invertible module, announced in the module docstring, is not in this file.

Stacks Project, Tag 01CT, Tag 040A, Tag 0B8K, Tag 0B8M, Tag 0B8N, Tag 0FNV and Tag 01CD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleDual/Evaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isoOfTensorIsoUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
