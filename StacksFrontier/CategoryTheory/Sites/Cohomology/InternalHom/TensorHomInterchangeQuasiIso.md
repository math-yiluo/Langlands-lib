# Retracts and the single-degree tensor–Hom interchange

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchangeQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The tensor–Hom interchange `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is natural in the internal-Hom source complex `N`, so it is a functor to the arrow category in that contravariant variable (`interchangeArrowFunctor`). Consequently the interchange map for a retract of a source is a retract of the comparison for the larger source, and quasi-isomorphy descends to the retract (`tensorHomInterchange_quasiIso_of_retract`). The file also records that `tensorTotalMap` is functorial in both arguments at once (`tensorTotalMap_comp`) and preserves isomorphisms (`isIso_tensorTotalMap`), that a total tensor product with a zero factor vanishes (`tensorTotal_isZero_of_isZero_right`), the zero-source case `tensorHomInterchange_quasiIso_of_isZero`, and `homUnitReindexIso`, the isomorphism of the internal Hom out of a complex concentrated in degree `k` at the unit with the sign-free reindexing of the target by `k`.

A complex concentrated in one degree at a direct summand of a finite free module is a retract of the complex concentrated there at the finite free module (`exists_retract_single_of_isFiniteFreeSummand`). This reduces quasi-isomorphy of interchange in the single-degree summand case to the finite-free case, which is a hypothesis of `tensorHomInterchange_quasiIso_single_of_isFiniteFreeSummand`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
