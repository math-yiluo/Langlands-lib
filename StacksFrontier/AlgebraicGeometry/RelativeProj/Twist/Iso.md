# Invertibility of the twist map for degree-zero localization

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Iso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : 𝒜 →+*ᵍ ℬ` be a graded ring map with `ℬ₊ ≤ 𝒜₊.map φ`, inducing `u = Proj.map φ : Proj ℬ ⟶ Proj 𝒜`, and let `θ = twistMap φ hφ n : u^* 𝒪_{Proj 𝒜}(n) ⟶ 𝒪_{Proj ℬ}(n)` be the twist comparison. If `u` is an open immersion, `isIso_twistMap_of_bijective` makes `θ` an isomorphism provided the section comparison `sectionsMap` is bijective over `u(V)` for every open `V` of `Proj ℬ`.

Three general lemmas serve the proof. `isIso_of_app_isIso`: a morphism of sheaves of modules that is an isomorphism on sections over every object is an isomorphism. `homEquiv_leftAdjointUniq_hom_app_comp` and `leftAdjointUniq_hom_app_comp_homEquiv_symm` compare adjoint transposes along two adjunctions with the same right adjoint, and `isIso_homEquiv_symm_of_isIso` deduces that a transpose along one is an isomorphism when the transpose along the other is. The restriction of the pushed-forward comparison is bijective on sections, the counit of the restriction adjunction is invertible, so the transpose along restriction is an isomorphism, and the last lemma passes this to `θ`, the transpose along pullback.

If `φ` is in each degree the localization of `𝒜` away from `g ∈ 𝒜 0`, then `u` is an open immersion with image `D₊(g)`, the criterion applies, and `isIso_twistMap` gives that `θ` is an isomorphism for every `n : ℤ`. Neither arbitrary affine opens of the base nor compatibility with the multiplication maps is treated.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NO](https://stacks.math.columbia.edu/tag/01NO) | `isIso_twistMap` | the twist comparison is an isomorphism, for a degreewise localization away from a degree-zero element; the descent to a general affine open and the compatibility with the multiplication maps are not covered |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
