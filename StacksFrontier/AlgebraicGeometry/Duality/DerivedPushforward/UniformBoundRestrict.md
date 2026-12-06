# A local upper bound on derived direct image

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.UniformBoundRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S be quasi-compact and quasi-separated, and let j : V ⟶ S be an open immersion with V quasi-compact. `exists_isLE_derivedPushforwardPullback_obj_locallySmall` gives an integer N such that j^*Rf_*E has cohomology zero above d + N − 1 whenever E in D(𝒪_X) has quasi-coherent cohomology and no cohomology above d. The derived categories are the locally small models.

In the pullback square with U = X ×_S V, open base change (Tag 08FE, `Stacks.Cohomology.derivedPushforwardRestrictIso`) identifies this object with Rg_*(E|_U), where g : U ⟶ V. The open restriction is exact and preserves quasi-coherence and the upper bound; the morphism g remains quasi-compact and quasi-separated, so the uniform bound at an arbitrary model, `exists_isLE_derivedPushforward_obj_anyModel`, applies over V. No quasi-compactness of S is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
