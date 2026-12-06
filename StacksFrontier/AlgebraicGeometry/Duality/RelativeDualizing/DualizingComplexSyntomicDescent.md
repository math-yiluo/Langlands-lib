# Ascent of dualizing complexes under syntomic pullback

Module `StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexSyntomicDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a syntomic morphism of locally Noetherian schemes, not necessarily surjective. For K ∈ D(𝒪_Y) with quasi-coherent cohomology, `isDualizingComplex_derivedPullback_of_syntomic` shows that if K is a dualizing complex, then Lf^*K is a dualizing complex on X.

The flat comparison `derivedPullbackIsoMapDerivedCategory` computes the derived pullback by applying ordinary pullback to complexes. For affine opens V ⊆ f⁻¹(U), `restrictedDerivedPullbackModelIso` compares the pullback of an affine model for K|_U with the derived extension of scalars along Γ(U, 𝒪_Y) → Γ(V, 𝒪_X); it uses the compatibility of pullback with open restriction (`derivedPullbackRestrictionSquareIso`) and the ordinary affine comparison (`affineModelPullbackDerivedIso`). `exists_model_hasDualizingModelOn_iff` uses quasi-coherent cohomology to find a model and identifies the two chart conditions with dualizing properties of the corresponding ring complexes.

On such charts the ring homomorphism is syntomic, hence a flat local complete intersection. Its polynomial presentation gives the upper-shriek construction, and the relative dualizing object is invertible with the tensor comparison to extension of scalars. This transfers the dualizing property to the affine pulled-back model. `isDualizingComplex_of_affineLocalAscent` globalizes via `isDualizingComplex_iff_forall_exists_hasDualizingModelOn`, the pointwise form of Tag 0A86.

Everything is stated at the standard model of the derived categories, and the derived pullback is the ringed-space one at that model. The module docstring also announces the descent direction and the three equivalences of Tag 0E4N; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexSyntomicDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 13 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Duality.exists_affineOpens_surjective_resLE`, `Stacks.Duality.isDualizingComplex_iff_derivedPullback_of_flat_lci`, `Stacks.Duality.isDualizingComplex_iff_derivedPullback_of_gorenstein`, `Stacks.Duality.isDualizingComplex_iff_derivedPullback_of_syntomic`, `Stacks.Duality.isDualizingComplex_of_affineLocalDescent`, `Stacks.Duality.isDualizingComplex_of_isDualizingComplex_derivedPullback`, `Stacks.Duality.surjective_comap_appLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
