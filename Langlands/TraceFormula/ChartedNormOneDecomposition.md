# The two-place decomposition of the norm-one group in local charts

Let `G` be an affine group scheme locally of finite type over a number field `F`, let
`p₁ ≠ p₂` be finite places, `q` a `CanonicalNormOneProjection F G`, and let
`c₁ : G(F_{p₁}) ≃ X₁`, `c₂ : G(F_{p₂}) ≃ X₂` be isomorphisms of topological groups (charts of
the two local groups). Write `A¹` for the norm-one away group
`normOneAwayTwoFinitePlaces F G p₁ p₂`.

* `chartedNormOneDecomposition q hne c₁ c₂ : (X₁ × X₂) × A¹ ≃ₜ* normOneSubgroup F G` is the
  decomposition `normOneTwoFinitePlaceDecomposition` precomposed with the inverse charts
  (`chartedNormOneDecomposition_apply`); the product of the charts with the identity of `A¹` is
  formed with the Library's `Langlands.JacquetLanglands.continuousMulEquivProdCongr`.
* `chartedNormOneDecomposition_symm_apply`: the coordinates of a norm-one point `y` are
  `((c₁ y_{p₁}, c₂ y_{p₂}), normOneAwayFactor y)`.
* `canonicalNormOneAverage_charted`: for `G` connected reductive, functions `f₁` on `X₁`, `f₂`
  on `X₂` and a function `fw` on the adelic points invariant under right multiplication by the
  points at `p₁` and at `p₂`, the canonical average of
  `z ↦ f₁(c₁ z_{p₁}) f₂(c₂ z_{p₂}) fw(z)` is the function
  `y ↦ f₁(y₁) f₂(y₂) W(y_A)` of the charted coordinates `((y₁, y₂), y_A)` of `y`, where
  `W(a)` is the canonical average of `fw` at `a`. It is
  `canonicalNormOneAverage_twoFinitePlace` in the charted coordinates.
* `CanonicalNormOneProjection.proj_rational`: `q.proj` sends a rational point to itself,
  viewed in the norm-one group.
* `normOneAwayFactor_rationalNormOne`: the away coordinate of a rational norm-one point is the
  norm-one projection of the away component of the rational point
  (`normOneAwayProjection_awayTwoFinitePlaceProjection`).

The decomposition is derived in the Library; it is not quoted from a source. It gives the
coordinates in which global orbital integrals of factorizable functions are factored into local
orbital integrals (Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, §A.1.c, printed p. 44; Getz–Hahn, *An Introduction to Automorphic
Representations*, 2024, Lemma 17.8.3, printed pp. 463–464).
