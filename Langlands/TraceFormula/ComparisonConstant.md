# The constant of the cuspidal trace comparison and the constants of trace factorizations

Module `Langlands.TraceFormula.ComparisonConstant`.

## Setting

`E` is a number field, `A` a finite-dimensional `E`-algebra with unit group scheme
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, and `G = GL_n` over `E`. Two
distinct finite places `p₁ ≠ p₂` carry division algebras `Δ_j` with isomorphisms
`t_j : E_{p_j} ⊗[E] A ≃ Δ_j`, and `sInf` is a matrix chart of `E_∞ ⊗[E] A`.

The cuspidal trace comparison `DivisionAlgebraCuspidalProductTraceComparisonStatement`
(`Langlands/TraceFormula/DivisionAlgebraCuspidalProductTraceComparisonStatement.lean`) produces
a constant `c > 0`, subgroups `U' v` of `G'(E_v)` and a *box clause*: for every Haar measure
`μinf` on `G(E_∞)`, every measurable archimedean set `W` and all measurable sets `V_j ⊆ GL_n(E_{p_j})`
and `V'_j ⊆ Δ_j^×` of finite nonzero measure,

```
c · vol_G {y : y_∞ ∈ W, y_{p_j} ∈ V_j, y_p ∈ GL_n(O_p) for p ≠ p₁, p₂} · μ'₁(V'₁) · μ'₂(V'₂)
  = vol_{G'} {y : chart(y_∞) ∈ W, t_j(y_{p_j}) ∈ V'_j, y_p ∈ U' p for p ≠ p₁, p₂} · μ₁(V₁) · μ₂(V₂),
```

where `vol` is the fixed Haar measure `Measure.haar` of the adelic points and `μ_j`, `μ'_j` are
the local measures of the statement. The theorem of this module takes this clause verbatim as
the hypothesis `hbox`.

A summand of the canonical `L²` space of `G'` or of `G` with exact trace factorization data
(`SummandFactorization`, module `Langlands.TraceFormula.SummandFactorization`) has a constant
`c_D > 0`, a finite set `Ebad` of finite places outside which the compact open subgroup `U p`
has volume one, and the box identity

```
vol {y : y_∞ ∈ W, y_p ∈ U p for all finite p} = c_D · μinf(W) · ∏_{p ∈ Ebad} μp(U p)
```

for measurable `W` of finite nonzero measure (field `box`).

## Results

- `constant_mul_eq_of_boxes`: an identity in `ENNReal`. If
  `X₂ = c₂ · w · (m₁ · (m₂ · π))`, `X₁ = c₁ · w · (m'₁ · (m'₂ · π))` and
  `c · X₂ · m'₁ · m'₂ = X₁ · m₁ · m₂` with `w, m₁, m₂, m'₁, m'₂, π` nonzero and finite and
  `c, c₁, c₂ ≥ 0` real, then `c · c₂ = c₁`.
- `measure_openSubgroup_ne_zero`: an open subgroup has nonzero Haar measure.
- `constant_mul_eq_of_cuspidalComparison`: let `D₁` be factorization data of a summand of
  `L²([G'])` for compact open subgroups `U₁ p` and Haar measures `μp₁ p`, and `D₂` factorization
  data of a summand of `L²([G])` for `U₂ p = GL_n(O_p)` (hypothesis `hU₂v`) and Haar measures
  `μp₂ p`, with archimedean Haar measures `μinf₁` and `μinf₂`. Assume:
  - `U₁ p = U' p` at every finite place `p ≠ p₁, p₂` (hypothesis `hU₁v`);
  - at `p_j` there are measurable sets `V_j ⊆ GL_n(E_{p_j})` and `V'_j ⊆ Δ_j^×` whose preimages
    under the local identifications are `U₂ p_j` and `U₁ p_j`, with
    `μ_j(V_j) = μp₂ p_j (U₂ p_j)` and `μ'_j(V'_j) = μp₁ p_j (U₁ p_j)`;
  - `W ⊆ G(E_∞)` is measurable with `0 < μinf₂(W) < ∞`, and `W₁ ⊆ G'(E_∞)` is a measurable set
    whose points are exactly those whose chart image lies in `W`, with `μinf₁(W₁) = μinf₂(W)`;
  - `μp₁ p (U₁ p) = μp₂ p (U₂ p)` at every finite place `p ≠ p₁, p₂`.

  Then `c · c_{D₂} = c_{D₁}`.

So the constant of the comparison is the ratio of the constants of the two factorizations. With
the multiplicative relation, the comparison of traces of `R(f')` and `R(f)` for matching test
functions turns into a comparison of the sums of products of local characters in which no
constants remain.

## Proof

Both sides of `hbox` are boxes of the two factorizations once the sets are chosen as above: the
split set equals `{y : y_∞ ∈ W, y_p ∈ U₂ p for all p}` and the division set equals
`{y : y_∞ ∈ W₁, y_p ∈ U₁ p for all p}`. These are set extensionalities, with a case distinction
on `p = p₁`, `p = p₂` and otherwise.

Let `T = Ebad(D₁) ∪ Ebad(D₂) ∪ {p₁, p₂}` and `T₂ = T \ {p₁, p₂}`. Outside its own `Ebad` each
factorization has subgroups of volume one, so its product over `Ebad` equals the product over `T`
(`Finset.prod_subset`). Splitting off `p₁` and `p₂` (`Finset.mul_prod_erase`) gives
`vol(U p₁) · (vol(U p₂) · ∏_{T₂} vol(U p))`. By the last hypothesis the products over `T₂` agree
for the two factorizations. The box identities of `D₂` and `D₁` and the instance of `hbox` then
have the shape of `constant_mul_eq_of_boxes`, with

- `w = μinf₂(W) = μinf₁(W₁)`,
- `m_j = μp₂ p_j (U₂ p_j)` and `m'_j = μp₁ p_j (U₁ p_j)`,
- `π` the common product over `T₂`.

These are all finite (compact subgroups, `W` of finite measure) and nonzero (open subgroups,
`W` of nonzero measure). In `constant_mul_eq_of_boxes`, multiplying both sides by the product `Q`
of these quantities turns all three identities into one identity between `Q · ofReal(c · c₂)`
and `Q · ofReal(c₁)`. Cancelling `Q`, which is nonzero and finite, and using
`ENNReal.ofReal_eq_ofReal_iff` for nonnegative reals gives `c · c₂ = c₁`.
