# Detecting a biproduct map by its stalks

Module `StacksFrontier.AlgebraicGeometry.FreeStalkBasis.BiprodPowStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme and 𝒢 a sheaf of 𝒪_X-modules, with n-fold biproduct 𝒢^{⊞n} (`Scheme.Modules.biprodPow`, defined elsewhere as 𝒢 ⊞ 𝒢^{⊞(n−1)}). The file shows that a morphism out of 𝒢^{⊞n} can be tested for invertibility on stalks, one summand at a time.

## Main definitions and results

- `Scheme.Modules.biprodPowIncl` and `Scheme.Modules.biprodPowProj`: the j-th inclusion 𝒢 → 𝒢^{⊞n} and projection 𝒢^{⊞n} → 𝒢, for j ∈ Fin n, by recursion on n.
- `Scheme.Modules.biprodPowDesc`: the morphism 𝒢^{⊞n} → ℳ assembled from n morphisms ψ_j : 𝒢 → ℳ, with `biprodPowIncl_desc`: incl j ≫ desc ψ = ψ_j.
- `biprodPowIncl_proj` and `biprodPow_total`: the biproduct identities incl j ≫ proj j′ = δ_{jj′} and ∑_j proj j ≫ incl j = 𝟙.
- `Scheme.Modules.toPresheaf_additive` and `toPresheaf_stalkFunctor_additive`: the forgetful functor to presheaves of abelian groups is additive, as is its composite with the stalk functor at a point x. Additivity follows from preservation of binary products.
- `bijective_sum_map_biprodPowIncl`: for an additive functor F from X-modules to abelian groups, c ↦ ∑_j F(incl j)(c_j) is a bijection (Fin n → F(𝒢)) → F(𝒢^{⊞n}), with inverse z ↦ (F(proj j) z)_j. Only the two biproduct identities pushed through F are used.
- `isIso_biprodPowDesc_of_bijective_sum_stalkMap`: `biprodPowDesc G M n ψ` is an isomorphism if, at every point x, the map (g_j) ↦ ∑_j (ψ_j)_x(g_j) from n-tuples of stalks of 𝒢 to the stalk of ℳ is bijective. The proof identifies the stalk of 𝒢^{⊞n} with n-tuples by the previous result and applies the stalkwise isomorphism criterion `isIso_of_isIso_stalk`.

This is a test for an assembled map; no tensor product or trivialization is constructed. The application of the criterion to the inclusions themselves, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FreeStalkBasis/BiprodPowStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_biprodPowDesc_biprodPowIncl`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
