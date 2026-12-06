# Trace maps from flat base change of sections

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FlatTrace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square `IsPullback p k iX q`, Y = X ×_S T, over affine bases S and T, put A = Γ(S, 𝒪_S), B = Γ(T, 𝒪_T) and `p : Y ⟶ X`. For quasi-coherent F, `bijective_sectionsBaseChangeMap_of_cover` proves section base change on an open covered by finitely many affine opens with affine pairwise intersections when B is flat over A. Use the sheaf equalizer on the cover, flatness to preserve it, and the affine base-change comparisons on cover members and intersections. `bijective_sectionsBaseChangeMap_of_isSeparated` supplies the cover on quasi-compact opens when X → S is separated.

Suppose the comparison is bijective on every open. For an A-linear map f : B → A, `traceSectionsOf` applies the inverse comparison and the map b ⊗ s ↦ f(b) s. Compatibility with scalar multiplication and restriction gives `traceOf`, a morphism of modules p_* p^* F ⟶ F. `twistedUnit_comp_traceOf` identifies composition with the b-twisted unit with multiplication by the pulled-back f(b). With B free over A, coordinate functionals detect zero tensors, and `eq_zero_of_forall_traceOf_app_eq_zero` and `eq_zero_of_forall_comp_traceOf_eq_zero` detect zero sections and morphisms by all these traces. The trace construction assumes bijectivity on all opens, not just the quasi-compact ones used in the preceding comparison theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/FlatTrace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
