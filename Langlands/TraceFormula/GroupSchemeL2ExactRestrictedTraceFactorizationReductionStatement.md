# Restricted tensor product trace factorization with the exact Haar constant from its local inputs (statement)

Module `Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement`
contains one proposition definition and no proof:

- `Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement`.

The proposition is an implication between Library statements:

```
FinitePlaceFactorOccurrenceStatement.{0, 0, 0} →
  InfiniteFactorOccurrenceStatement.{0, 0, 0} →
    Hecke.IntegralFamilyCornerCommutativityStatement.{0} →
      GroupSchemeL2ExactRestrictedTraceFactorizationStatement
```

The hypotheses and their universe levels are those of
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationReductionStatement`, whose page
describes the three local statements and why `G(𝔸_F)` with the inclusions of `G(F_v)` and of
`G(F_∞)` satisfies their conditions. The conclusion is
`Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement`: the
conclusion of `GroupSchemeL2RestrictedTraceFactorizationStatement`, with in addition
`μp p (U p) = 1` for every finite place `p ∉ Ebad` and, for every measurable `W ⊆ G(F_∞)` with
`0 < μinf W < ∞`,

`Measure.haar {y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p} = c · μinf W · ∏_{p ∈ Ebad} μp p (U p)`,

for the same constant `c > 0` as in the trace formula.

## Why the implication holds

Steps 1–6 on the page of `GroupSchemeL2RestrictedTraceFactorizationReductionStatement` derive
every clause of `GroupSchemeL2RestrictedTraceFactorizationStatement` from the three hypotheses.
Two of its choices give the additional clauses.

1. **Normalization outside `Ebad`.** Step 3 puts into `Ebad` every place with
   `μp p (U p) ≠ 1`; these are finitely many by hypothesis. So `μp p (U p) = 1` for `p ∉ Ebad`.
2. **The constant.** Let `G^{Ebad}` be the closed subgroup of adelic points with components `1`
   at `∞` and at the places of `Ebad`, so that
   `G(𝔸_F) ≅ G(F_∞) × ∏_{p ∈ Ebad} G(F_p) × G^{Ebad}`, and let `ν` be the Haar measure on
   `G^{Ebad}` whose product with `μinf` and the `μp p`, `p ∈ Ebad`, is `Measure.haar`. Take
   `c = ν(K^{Ebad})`, where `K^{Ebad}` is the compact open subgroup of points of `G^{Ebad}` with
   components in `U p` for all `p ∉ Ebad`. The set `{y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p}` is the
   product `W × ∏_{p ∈ Ebad} U p × K^{Ebad}`, which gives the volume identity.
3. **The same constant in the trace formula.** For a finite set `S ⊇ Ebad`, step 6 of the
   reduction writes `R(f)` as `X_∞ ∘ ∏_{p ∈ S} X_p ∘ c_S · E_S`, where `c_S` is the volume of
   `K^S` for the analogous Haar measure on `G^S` and `E_S` is the projection onto the
   `K^S`-fixed vectors. Comparing the volumes of `C × ∏_{p ∈ S} U p × K^S` and
   `C × ∏_{p ∈ Ebad} U p × K^{Ebad}` (the same set) for a compact neighbourhood `C` of `1` in
   `G(F_∞)`, and using `μp p (U p) = 1` for `p ∈ S ∖ Ebad`, gives `c_S = c`. So the trace formula
   of step 6 holds with the constant `c` of the volume identity.

## Use and provenance

This is derived content, formulated for the Library: an implication between Library
statements, which isolates the local theorems that the factorization of `L²([G])` with its
exact Haar constant needs. The mathematics is that of
`GroupSchemeL2RestrictedTraceFactorizationReductionStatement` (Flath's factorization and
Folland's tensor product theorem), together with the normalization of the product Haar measure
on `G(𝔸_F)` by `μp v (U v) = 1` for almost all `v`.

Sources:

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`.
  - §5.6, (5.12)–(5.14) (printed pp. 150–151, PDF pp. 165–166): the restricted product, the
    product Haar measure normalized by `∫_{K_v} d_r g_v = 1` for almost all `v`, and the
    idempotents `e_{K_v}`.
  - Theorem 5.7.1 (printed p. 152, PDF p. 167) and Theorem 6.6.1 (printed p. 170,
    PDF p. 184): Flath's theorem and the decomposition `π_∞ ⊗̂ π^∞`.
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math.
  33, part 1 (1979), registered `flath-1979-tensor-products`: §4 and Theorem 4 (printed
  p. 182).
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed. (2015), registered
  `folland-2015-abstract-harmonic-analysis-second`: Theorem 7.17 and its proof (printed p. 237,
  PDF p. 250).
