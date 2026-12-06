# Dualizing sheaves on projective space after twisting

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Noetherian ring, ω_A a dualizing A-module (`IsDualizingRingModule`), and p : ℙⁿ_A → Spec A projective n-space. For all integers d and k, `isDualizingComplex_singleFunctor_pullback_tensor_twistOver` shows that p^*ω̃_A ⊗ 𝒪(d), placed in cohomological degree k, is a dualizing complex on ℙⁿ_A, at every model of its derived category. It assumes a dualizing *module*, not merely the existence of an arbitrary dualizing complex on the base.

The argument first passes from the module to a single-degree dualizing complex by shifting (`IsDualizingRingModule.isDualizingComplex_singleFunctor`), then sheafifies on Spec A (`isDualizingComplex_singleFunctor_tilde`, through the extension of scalars along A ≅ Γ(Spec A, ⊤)). The projection p is smooth, hence syntomic, and flat; dualizing complexes ascend along it, and its derived pullback of the single-degree sheaf agrees with ordinary pullback (`isDualizingComplex_singleFunctor_pullback_tilde_standard`). On each standard affine open the twist is trivial by `twistOverRestrictStandardOpenIso`, so the tensor product restricts there like p^*ω̃_A (`restrictTensorIsoOfRestrictIsoUnit`). The cover lemma `isDualizingComplex_singleFunctor_of_restrict_iso`, on a locally Noetherian scheme, transfers dualizingness in a fixed degree across isomorphisms of restrictions to an affine open cover. The result at the standard model passes to any model by `isDualizingComplex_singleFunctor_model_iff`. The file proves that this module is dualizing; it does not identify the twisted inverse image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpace/DualizingTwistChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
