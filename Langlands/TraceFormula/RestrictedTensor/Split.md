# Splitting the integrated action of a test function with a unit tail

The module `Langlands.TraceFormula.RestrictedTensor.Split` computes the integrated action of an
adelic test function of the form

`f(g) = finf(g_∞) · ∏_{p ∈ Σ} w_p(g_p) · 1[g_v ∈ U v for all finite v ∉ Σ]`

for a finite set `Σ` of finite places, an integrable `finf` on `G(F_∞)`, Schwartz–Bruhat
functions `w_p` on `G(F_p)`, and a family `U` of compact open subgroups.

In the adelic statements `exists_tailSplit` and `exists_uniformTailSplit`, `F` is a number
field and `G` is an affine group scheme locally of finite type over `F`. The hypothesis
`LocallyOfFiniteType` is part of the Lean statements; the proof uses it through `isOpen_tail`
and through the second countability of the selected factors of the module `AdelicSplitting`. The groups `G(F_v)` at the finite places are
assumed locally compact and carry their Borel measurable structures.

## Contents

* `commute_integrate_integrate`: let two groups with measures act on a complex Banach space
  by norm-preserving operators with almost everywhere strongly measurable orbit maps. If every
  operator of the first action commutes with every operator of the second, the integrated
  operators (`integrate`) of any two weights commute.
* `integrate_split`: let `A` and `Lᵢ` (`i < n`) be second countable topological groups with
  their Borel measurable structures, with continuous homomorphisms `projᵢ : A → Lᵢ` and
  `incᵢ : Lᵢ → A` such that `projⱼ (incᵢ x)` is `x` for `j = i` and `1` otherwise, and such that
  `incᵢ x` commutes with every `z` with `projᵢ z = 1`. Then `A ≅ (∏ᵢ Lᵢ) × D` (`splitFactors`),
  where `D` is the common kernel of the projections, assumed second countable. Let `μᵢ` and
  `ν_D` be σ-finite measures on `Lᵢ` and `D` and let `ν` be the image of `(∏ᵢ μᵢ) × ν_D` under
  this isomorphism. Let `π` be an action of `A` on a complex Banach space by norm-preserving
  operators with continuous orbit maps. For a weight `g ↦ (∏ᵢ fᵢ(projᵢ g)) · w(g)` with
  `w (g · incᵢ x) = w g` for all `g`, `i`, `x`, the integrated operator is the ordered product
  of the local integrated operators of the `fᵢ`, times the integrated operator of `w`
  restricted to `D`.
  The proof transports the integral along the splitting isomorphism, applies Fubini
  (`integrate_prod`) and the finite product formula (`integrate_finProduct`).
* `atPlace_selectedInsertion`: an inserted archimedean point, or a point inserted at a place
  of `Σ`, has trivial component at every finite place outside `Σ`.
* `exists_tailSplit`: let `G` be affine and locally of finite type over the number field `F`,
  with the groups `G(F_v)` at the finite places locally compact. Assume that the open subgroups
  `U v` are compact, that their extension by the full archimedean groups is a uniformly
  integral family (`IsUniformlyIntegral`), and that every adelic point has components in `U v`
  for almost all `v`. Let `μ_p`, `μ∞` and `ν` be Haar measures on `G(F_p)`, `G(F_∞)` and `G(𝔸_F)`. Then for
  every finite set `Σ` there is `κ > 0` with
  * `ν {g | g_∞ ∈ C, g_v ∈ U v for all v} = μ∞(C) · ∏_{p ∈ Σ} μ_p(U p) · κ` for every set `C`
    of archimedean points;
  * for every isometric action `π` with continuous orbit maps on a complex Hilbert space, every
    `μ∞`-integrable `finf` and all Schwartz–Bruhat functions `w_p` such that `f` is
    `ν`-integrable, the integrated operator of `f` is
    `(∏_{p ∈ Σ} π(w_p)) ∘ π_∞(finf) ∘ κ · E_Σ`, the product being taken in the order of the list
    `Σ.toList`, with `E_Σ = tailProjection U π Σ` the orthogonal projection onto the vectors
    fixed by `compactTail U Σ`.

## Proof of `exists_tailSplit`

The archimedean group and the groups `G(F_p)`, `p ∈ Σ`, are the selected factors of the
module `AdelicSplitting`; the complementary factor `D` consists of the points with trivial
archimedean component and trivial components at the places of `Σ`. Haar measure `ν_D` on `D`
is normalized so that `ν` is the image of the product measure (`exists_productHaar`), and
`κ = ν_D(compactTail U Σ)`. This subgroup of `D` is open (it is the trace on `D` of the open
subgroup `tail U Σ`, by `isOpen_tail`) and compact (`isCompact_compactTail`), so `κ` is
positive and finite.

The box is the image of the product of the local boxes `C`, `U p` (`p ∈ Σ`) and the compact
tail in `D`, so its measure is the product of the measures. For the operator identity,
`integrate_split` writes the integrated operator of `f` as the product of the local operators,
in the order of an enumeration of the selected factors, times the integrated operator of the
indicator of the compact tail over `D`. The local operators pairwise commute, so the product
can be reordered to the Hecke operators of the `w_p` followed by the archimedean operator. The
last factor is `κ` times the projection onto the fixed vectors of the compact tail
(`integratedIsometricAction_indicator_subgroup`).

## A uniform constant

`exists_uniformTailSplit_box`: under the hypotheses of `exists_tailSplit` (including that `G`
is affine and locally of finite type over `F`), if `Ebad` is a finite set of finite places and
`μ_p(U p) = 1` for all `p ∉ Ebad`, one constant `κ > 0` satisfies the box identity of
`exists_tailSplit` for `Ebad`,
`ν {g | g_∞ ∈ C, g_v ∈ U v for all v} = μ_∞(C) · ∏_{p ∈ Ebad} μ_p(U p) · κ` for every set `C`
of archimedean points, and the operator identity of `exists_tailSplit` for all finite sets
`Σ ⊇ Ebad`. The constant is `κ_{Ebad}`, the constant of `exists_tailSplit` for `Ebad`, which
satisfies the box identity by construction. For the operator identity, let `C` be a compact
neighbourhood of `1` in `G(F_∞)`, so `0 < μ_∞(C) < ∞`, and let `κ_Σ` be the constant of
`exists_tailSplit` for `Σ`. The box identities for `Σ` and for `Ebad` give
`μ_∞(C) · ∏_{p ∈ Σ} μ_p(U p) · κ_Σ = μ_∞(C) · ∏_{p ∈ Ebad} μ_p(U p) · κ_{Ebad}`, the two
products agree because the extra factors are `1`, and they are positive and finite because
each `U p` is open and compact. Hence `κ_Σ = κ_{Ebad}`.

`exists_uniformTailSplit` is the operator part of `exists_uniformTailSplit_box`: one constant
`κ > 0` satisfies the operator identity for all finite sets `Σ ⊇ Ebad`.
