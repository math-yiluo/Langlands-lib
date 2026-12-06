# Detecting bounded-below complexes by projective twists

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an affine scheme S, a nonzero quasi-coherent module on ℙⁿ_S receives a nonzero map from some 𝒪(−m), m ≥ 0 (`exists_twistOver_hom_ne_zero`). A nonzero finite-type quasi-coherent subobject exists by the filtered-colimit description on quasi-compact quasi-separated schemes (`exists_finiteType_subobject_arrow_ne_zero`; the instances `compactSpace_projectiveSpaceOver` and `quasiSeparatedSpace_projectiveSpaceOver` supply these properties for ℙⁿ_S). A finite sum of nonpositive twists surjects onto that subobject, and at least one component has nonzero composite.

For an object K of the derived category of modules on ℙⁿ_S, over any base S, `subsingleton_twistOver_shift_hom` propagates vanishing of all maps from all shifts of 𝒪, 𝒪(−1), …, 𝒪(−n) to every twist 𝒪(−m), m ≥ 0. It uses the derived pullback of the flat integral twists (`derivedPullbackTwistIso`) and the derived adjunction with the integral model ℙⁿ_ℤ (`twistHomEquiv`), where the Koszul generation step propagates the vanishing. Over an affine base, `isZero_of_subsingleton_twistOver_shift_hom` takes K bounded below with quasi-coherent cohomology sheaves and vanishing maps from all shifts of every 𝒪(−m): a nonzero lowest cohomology sheaf would give a nonzero map from a shifted twist into K, so K = 0. Combined with the Koszul step, the finite family 𝒪, …, 𝒪(−n) detects zero in this bounded-below setting; the file proves no unbounded compact-generation theorem.

The derived categories are the locally small models `Scheme.Modules.hasDerivedCategory`, set as local instances.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpace/TwistGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
