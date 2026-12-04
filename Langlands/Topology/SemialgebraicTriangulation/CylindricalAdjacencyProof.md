# Proof of the cylindrical decomposition with continuous extension of its sections

`Langlands.Topology.SemialgebraicTriangulation.cylindricalAdjacency` proves exactly the Library
proposition `Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyStatement`,
imported from `Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacency`. The statement
and its source (M. Coste, *An introduction to semialgebraic geometry*, Theorem 2.19, Thom's lemma
Proposition 3.2 and Lemma 3.5) are explained in that module's Markdown page. The supporting
results are in the modules under `Langlands.Topology.SemialgebraicTriangulation.Cylindrical`:

| Module | Content |
| --- | --- |
| `Cylindrical.Fibre` | fibre polynomials `fib x q`, specializations `spec x P`, `LcConst` |
| `Cylindrical.Certificate` | certificates `cert F s` for the number `nroots x F` of distinct complex roots |
| `Cylindrical.RootAttraction` | a complex root attracts roots of nearby specializations |
| `Cylindrical.OverBase` | `exists_sections`: continuous ordered real roots over the base set |
| `Cylindrical.SignInvariance` | `sign_graph_eq`, `sign_eq_of_sign_sub_eq`: sign invariance on graphs and bands |
| `Cylindrical.Thom` | Thom's lemma for relaxed sign conditions |
| `Cylindrical.Closure` | `exists_tendsto`, `roots_closure`: limits at the closure and roots there |

## Route

The proof follows the structure of Coste's argument but replaces the family `PROJ(Q)` of
principal subresultant coefficients by a simpler family, which suffices because the statement
only asks for some finite family `P'`.

Let `F = prodFib Q = ∏ q ∈ Q, finSuccEquiv ℝ n q`, a polynomial in `X 0` over the base
variables. Quasi-monicity of the members of `Q` is literally `LcConst (finSuccEquiv ℝ n q)`, so
`F` has a constant nonzero leading coefficient (`lcConst_prod`).

**Choice of `P'`.** `P'` is the image of `cert F` on `{0, …, deg F}`. By
`eval_cert_eq_zero_iff`, `cert F s` vanishes at `x` exactly when `spec x F` has at most `s`
distinct complex roots.

**Over `Z`.** Let `Z` be preconnected with every member of `P'` of constant sign on `Z`. Then
each `cert F s` with `s ≤ deg F` vanishes at `x ∈ Z` exactly when it vanishes at `y ∈ Z`
(`sign_eq_zero_iff`), so `nroots x F = nroots y F` (`nroots_eq_of_cert`). Now `exists_sections`
gives `l` and sections `ξ j`, continuous on `Z`, strictly ordered, whose values over `x ∈ Z` are
the real roots of `spec x F`, with persistence of zeros for every factor with constant leading
coefficient; each `finSuccEquiv ℝ n q`, `q ∈ Q`, is such a factor (`dvd_prodFib`).

- Sign invariance (clause 4): `sign_eq_of_sign_sub_eq` with `G = finSuccEquiv ℝ n q`, after
  rewriting `eval (Fin.cons t x) q` as `(fib x q).eval t` (`eval_cons_eq_eval_fib`).
- In particular each `q ∈ Q` has constant sign on every graph over `Z` (`sign_graph_eq`), which is
  the hypothesis of `Cylindrical.Closure`.

**The extended sections.** The functions of the statement are `extendFrom Z (ξ j)`, the extension
by limits (Mathlib's `extendFrom`). On `Z` they agree with `ξ j` because `ξ j` is continuous on
`Z` (`extendFrom_extends`), which gives strict monotonicity (clause 2) and lets clause 4 be
stated with the original sections.

- Continuity on the closure (clause 1): `continuousOn_extendFrom` applies because `ξ j` has a
  limit along `𝓝[Z] x0` at every `x0` in the closure of `Z` (`exists_tendsto`, which uses the
  closure of `Q` under `pderiv 0` and Thom's lemma).
- Roots at the closure (clause 3): `roots_closure`, after rewriting with
  `eval_cons_eq_eval_fib`.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
