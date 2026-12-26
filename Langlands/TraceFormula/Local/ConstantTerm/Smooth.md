# The constant term on smooth compactly supported functions over real Lie groups

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, §I.3.1,
pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`), define the normalized constant
term `f ↦ f_{M̃,ω}` on the space `C_c^∞(G̃(F))` of smooth compactly supported functions. Over an
archimedean field, `G(F)` is a real Lie group and `C_c^∞` carries its usual inductive limit
topology. This module states that the constant term `LeviChart.constantTerm` of the module
`Langlands.TraceFormula.Local.ConstantTerm.Basic` (with the formula of Waldspurger, *La formule
des traces locale tordue*, §5.4 p. 125, `waldspurger-2012-formule-traces-locale-tordue`)
preserves smoothness and is continuous for these topologies. A complex group is regarded as a
real Lie group.

## Smoothness on a twisted space

The twisted spaces `X` and `Y` carry no manifold structure of their own. The orbit maps
`g ↦ g δ` identify them with the groups.

- `SmoothFunction B I f`: for every `δ ∈ X`, the function `g ↦ f(g δ)` on the Lie group `G`
  (with model `I`) is smooth. Since `G` acts simply transitively on the left, two orbit maps
  differ by a right translation of `G`, which is smooth.
- `SmoothTwist B I`: every twisted adjoint automorphism `B.ad δ` (with `δ g = ad(δ)(g) δ`) is
  smooth. For a twisted space `G θ` this says that `θ` is smooth. It makes right translations of
  `X` smooth in the orbit charts, since `δ g = ad(δ)(g) δ`.

Smoothness is `ContMDiff` of order `⊤ : ℕ∞`, that is `C^∞`.

## Derivatives along one-parameter subgroups

For a continuous one-parameter subgroup `γ : ℝ → G` (a continuous homomorphism
`Multiplicative ℝ →ₜ* G`), `rightDeriv B γ f x` is the derivative at `t = 0` of
`t ↦ f(x γ(t))`. `iteratedRightDeriv B [γ₁, …, γₙ] f` is `D_{γ₁} ⋯ D_{γₙ} f`. In a Lie group the
continuous one-parameter subgroups are the `t ↦ exp(tZ)` for `Z` in the Lie algebra. On a
smooth function, `D_γ` is the left-invariant differential operator attached to `Z`. The
seminorms `sup_X |D_{γ₁} ⋯ D_{γₙ} f|`, on the functions supported in a fixed compact set,
define the topology of `C_c^∞`.

## Statements

The hypotheses on the groups are the following. `G` and `M` are real Lie groups (`IsManifold`
and `LieGroup` for models `I` and `I'` on finite-dimensional real vector spaces) and satisfy the
standing hypotheses of `Basic`. The twisted spaces are smooth, the Levi embedding `P.i` is
smooth, and `ω` is a continuous character of `G`.

- `ConstantTermSmoothStatement`: if `f` is smooth with compact support on `X`, then
  `P.constantTerm dg dm ω f` is smooth on `Y`.
- `ConstantTermSeminormStatement`: for every compact `S ⊆ X` there is a compact `T ⊆ Y` with
  the two properties below. Since `C_c^∞(X)` is a strict inductive limit of the Fréchet spaces of
  functions supported in compact sets, together they give continuity of the constant term from
  `C_c^∞(X)` to `C_c^∞(Y)`.
  - The constant term of every function supported in `S` is supported in `T`.
  - For every list `l` of one-parameter subgroups of `M`, there are a finite set `L` of lists of
    one-parameter subgroups of `G` and a constant `c` with the following property. For every
    smooth `f` supported in `S` and every `a`, if `|D_{l'} f| ≤ a` on `X` for all `l' ∈ L`, then
    `|D_l f_{M,ω}| ≤ c a` on `Y`.
- `ConstantTermSmoothnessStatement` is the conjunction of the two.

The reason to expect the estimate is the following. Right translation of `y` by `γ(t)`
corresponds, inside the integral at `(u, k)`, to right translation of `k⁻¹ j(y) u k` by the
one-parameter subgroup `t ↦ (uk)⁻¹ i(γ(t)) (uk)` of `G`. Expanding its generator in a basis of
the Lie algebra of `G` gives coefficients that are continuous in `(u, k)`. These coefficients are
bounded on the compact set of `(u, k)` that contribute for `f` supported in `S`. The factor
`δ_P^{1/2}` is a smooth character of `M` times a constant on each orbit.

The module states these properties and does not prove them.
