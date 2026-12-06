# Arbitrary complex models for the morphism K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L)

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with structure sheaf 𝒪 (`RingedSite.{u, u, u}`), with the hypotheses of `derivedTensorHomDiagonal` (sheafification, `WEqualsLocallyBijective`, an additive tensor product of 𝒪-modules with total tensor complexes). That morphism K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) of Tag 0BYS is built from chosen representatives; this file describes it from arbitrary ones: a K-flat A with Q(A) ≅ K, a K-injective I with Q(I) ≅ L, any N with Q(N) ≅ M, a K-injective J and a morphism q : Tot(A ⊗ I) → J inverted by Q.

## Main definitions and results

- `derivedTensorObjectsIsoOfModels`: K ⊗^L L ≅ Q(Tot(A ⊗ I)), for K-flat A and any I.
- `derivedTensorHomSourceIsoOfModels`: K ⊗^L RSheafHom(M, L) ≅ Q(Tot(A ⊗ SheafHom(N, I))).
- `derivedTensorHomTargetIsoOfModels`: RSheafHom(M, K ⊗^L L) ≅ Q(SheafHom(N, J)).
- `derivedTensorHomMapOfModels`: the interchange map Tot(A ⊗ SheafHom(N, I)) → SheafHom(N, Tot(A ⊗ I)) of Tag 0BYR followed by SheafHom(N, q).
- `derivedTensorHomDiagonal_eq_ofModels`: conjugated by the source and target comparisons, `derivedTensorHomDiagonal` is the class of `derivedTensorHomMapOfModels` for every such choice of A, I, N, J and q.
- `isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels`: hence the morphism is an isomorphism if and only if `derivedTensorHomMapOfModels` at any one choice is a quasi-isomorphism; `isIso_derivedTensorHomDiagonal_of_coversTop` lets this be checked after restriction to the members of a covering (with sheafification hypotheses on the slices).
- `isIso_derivedTensorHomDiagonal_iff_quasiIso_tensorHomInterchange_of_isFiniteFreeSummand`: if N has finitely many nonzero terms, each a direct summand of a finite free module, the morphism is an isomorphism if and only if the interchange map `tensorHomInterchange X A I N` alone is a quasi-isomorphism, since SheafHom(N, −) then preserves quasi-isomorphisms.

The characterisation is reached one variable at a time: `derivedTensorHomDiagonal_eq_ofModels_kInjectiveTarget` (arbitrary J and q), `derivedTensorHomDiagonal_eq_ofModels_kInjective` (and I), `derivedTensorHomDiagonal_eq_ofModels_kFlatModel` (and N), each time comparing the chosen K-injective model with the arbitrary one by a morphism of complexes and using the naturality lemmas (`derivedTensorObjectsIsoOfModels_naturality_right`, `derivedTensorHomSourceIsoOfModels_naturality_right`, `derivedTensorHomSourceIsoOfModels_naturality_source`, `derivedTensorHomTargetIsoOfModels_naturality_source`, `derivedTensorHomTargetIsoOfModels_comp_tensorTotalMap`, `derivedTensorHomMapOfModels_comp`, `derivedTensorHomMapOfModels_naturality_source`). For A, which admits no such morphism, a roof A ← P → `kFlatModel K` with P K-flat is used: `derivedTensorHomDiagonal_eq_ofModels_iff_of_kFlatMap` transports the characterisation along a map of K-flat representatives in both directions, and `derivedTensorHomDiagonal_eq_ofModels_congr_q` shows it depends on q only through Q(q). `derivedTensorObjectsIsoOfModels_chosen`, `derivedTensorHomSourceIsoOfModels_chosen` and `derivedTensorHomTargetIso_inv_comp_targetIsoOfModels` relate the comparisons to the chosen ones.

## Watch for

The module docstring also lists the specialisation of the complex-level map to the chosen models and the criterion for a K-injective Tot(A ⊗ I); neither is in the file. Whether the interchange map is a quasi-isomorphism for strictly perfect N is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 29 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedTensorHomMapOfModels_chosen`, `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_iff_quasiIso_tensorHomInterchange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
