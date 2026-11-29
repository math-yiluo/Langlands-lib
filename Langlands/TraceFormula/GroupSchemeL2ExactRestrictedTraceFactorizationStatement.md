# Restricted tensor product trace factorization with the exact Haar constant (statement)

Module `Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement`
contains one proposition definition and no proof:

- `Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement`.

It strengthens `Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`.
That statement writes the trace on an irreducible summand `P` of the canonical `L²([G])` of a
restricted tensor product test function as `c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)` for some
`c > 0`. The new statement determines `c` by the Haar measures alone, so the same constant
serves every summand `P`. A comparison of two trace formulas uses this to read off natural
multiplicities: the summands of a spectral side then all carry the same factor.

## Notation

The notation, the hypotheses on `F`, `G`, `U`, `μp`, `μinf` and the clauses of the conclusion
are those of `GroupSchemeL2RestrictedTraceFactorizationStatement`; its page explains them.
In addition:

- `infinite F G : AdelicGroupPoints F G → InfiniteAdelicGroupPoints F G` is the archimedean
  component `y ↦ y_∞`, and `atPlace F G (.inr p) y` is the component `y_p` at the finite place
  `p`;
- `Measure.haar` is the Haar measure on `G(𝔸_F)` used by `canonicalIntegratedAction`;
- `∏ p ∈ Ebad, μp p (U p)` is a finite product in `ℝ≥0∞`, and `ENNReal.ofReal c` is `c` as an
  extended nonnegative real.

## The statement

The hypotheses are exactly those of `GroupSchemeL2RestrictedTraceFactorizationStatement`. For
every irreducible closed invariant subspace `P` of `L²([G])`, the conclusion gives the same
local factors `ρ p`, the archimedean factor `σ` on `H`, the finite set `Ebad`, the realization,
isotypy and Hecke character clauses, and a real `c > 0` with three properties:

1. `μp p (U p) = 1` for every finite place `p ∉ Ebad`;
2. for every measurable `W ⊆ G(F_∞)` with `μinf W ≠ 0` and `μinf W ≠ ∞`,

   `Measure.haar {y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p} = c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`;
3. the trace clause of `GroupSchemeL2RestrictedTraceFactorizationStatement` holds with this
   `c`. For every finite set `S ⊇ Ebad` of finite places, every `μinf`-integrable `f_∞`
   with `σ(f_∞)` trace class and all `f_p ∈ SchwartzBruhat (G(F_p))` for `p ∈ S`, put
   `f(y) = f_∞(y_∞) ∏_{p ∈ S} f_p(y_p)` if `y_p ∈ U p` for all `p ∉ S`, and `f(y) = 0`
   otherwise. If `f` is integrable and the compression of `R(f)` to `P` is trace class,
   then its trace is `c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)`.

Property 2 for one `W` determines `c`, and the right side does not involve `P`. So two
summands `P`, `P'` give the same constant.

## Why the statement is true

Follow the argument on the page of `GroupSchemeL2RestrictedTraceFactorizationStatement`. Its
step 2 puts into `Ebad` every place where `μp v (U v) ≠ 1`; this is property 1. Its step 5
defines `c` by `Measure.haar = c · (μinf × ⊗'_v μp v)`, where `⊗'_v μp v` is the restricted
product measure on `G(𝔸_F^∞)` (Getz–Hahn, §5.6). It shows the trace formula with this `c`,
which is property 3.

For property 2, the set `{y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p}` is `W × ∏_v U v` under
`G(𝔸_F) = G(F_∞) × G(𝔸_F^∞)`. The restricted product measure gives `∏_v U v` the measure
`∏_v μp v (U v)`. By property 1 this product is `∏_{p ∈ Ebad} μp p (U p)`. So the
`Measure.haar`-volume of the set is `c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`.

An equivalent description of `c` avoids the restricted product measure. For a finite set
`S ⊇ Ebad`, let `G^S` be the closed subgroup of adelic points with trivial components at `∞`
and at the places of `S`. Then `G(𝔸_F) ≅ G(F_∞) × ∏_{p ∈ S} G(F_p) × G^S`. Let `ν_S` be the
Haar measure on `G^S` whose product with `μinf` and the `μp p`, `p ∈ S`, is `Measure.haar`.
Then `c = ν_S(K^S)`, with `K^S` the points of `G^S` with components in `U p` for `p ∉ S`. In the
trace, the indicator of `K^S` acts on `P` through `ν_S(K^S)` times the projection onto the
`K^S`-fixed vectors of the factor outside `S`. That projection has rank one, the tensor
product of the spherical lines.

## Derived content and differences from the sources

This is derived content, formulated for the Library. The sources give the factorization with
the product measure `μinf × ⊗'_v μp v`. The statement keeps the canonical `Measure.haar` and
records its ratio to the product measure through the volume identity of property 2. It does
not construct the restricted product measure. Property 1 makes the set `Ebad` of the
conclusion contain the places where `μp` does not normalize `U`.

## Sources

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`:
  §5.6, (5.12)–(5.14) (printed pp. 150–151, PDF pp. 165–166): the restricted product, the
  product Haar measure normalized by `∫_{K_v} d_r g_v = 1` for almost all `v`, and the
  idempotents `e_{K_v}`; Theorem 5.7.1 (Flath) and Theorems 6.6.1–6.6.3 (printed pp. 152 and
  170–171, PDF pp. 167 and 184–185).
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math.
  33, part 1 (1979), registered `flath-1979-tensor-products`: §4 and Theorem 4 (printed
  p. 182). The registered file is the Corvallis Part I volume, PDF pp. 175–178.
- The other sources of the factorization are those listed on the page of
  `GroupSchemeL2RestrictedTraceFactorizationStatement`.
