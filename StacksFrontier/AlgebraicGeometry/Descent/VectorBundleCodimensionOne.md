# Relative flatness of finite locally free modules

Module `StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism f : X ⟶ S and a quasi-coherent finite locally free module E on X, `isFlatOver_of_isFiniteLocallyFree` proves that E is flat over S at every point. Finite local freeness makes E flat, hence each stalk E_x flat over 𝒪_{X,x}. The stalk map 𝒪_{S,f(x)} → 𝒪_{X,x} is flat, so transitivity gives flatness of E_x over 𝒪_{S,f(x)}. No rank or dimension condition is imposed.

The module docstring announces the depth argument for descending a vector bundle along a proper flat family with normal base; apart from this flatness lemma, none of it is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/VectorBundleCodimensionOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.VectorBundleCodimensionOne.exists_isFiniteLocallyFree_pullback_iso_of_isIso_counit`, `AlgebraicGeometry.VectorBundleCodimensionOne.isIso_counit_of_isIso_stalk_of_codim_le_one`, `AlgebraicGeometry.VectorBundleCodimensionOne.nonempty_modulePullback_stalk_linearEquiv`, `AlgebraicGeometry.VectorBundleCodimensionOne.notMem_associatedPoints_of_isFlatOverAt`, `AlgebraicGeometry.VectorBundleCodimensionOne.surjective_of_isIso_cMap`, `AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_of_isNormal`, `AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_pullback`, `AlgebraicGeometry.VectorBundleCodimensionOne.two_le_depth_stalk_pushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
