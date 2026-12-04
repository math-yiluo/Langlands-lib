# Constant signs of a factor on the graphs and bands of the root sections

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.SignInvariance`. Given root
sections `ξ` of a polynomial `F` over a preconnected base set `Z`, as produced by
`Cylindrical.OverBase.exists_sections`, it shows that every factor `G` of `F` has constant sign
on each graph of a `ξ j` and on each band between consecutive graphs. This corresponds to the
sign-invariance part of Theorem 2.19 of M. Coste, *An introduction to semialgebraic geometry*
(printed p. 37), where it is deduced from Propositions 2.16 and 2.18; here it is deduced from
connectedness and the persistence of zeros in clause 4 of `exists_sections`.

## Elementary lemmas

- `exists_between_finset`: if `f i < f j` for all `i ∈ A`, `j ∈ B` (finite sets), some real
  number lies strictly between the two families.
- `eventually_sign_eq`: a real function tending to a nonzero limit eventually has the sign of the
  limit.
- `lt_iff_lt_of_sign_sub_eq`, `gt_iff_gt_of_sign_sub_eq`, `eq_iff_eq_of_sign_sub_eq`: if
  `sign (a - c) = sign (b - d)` then `a < c ↔ b < d`, `c < a ↔ d < b` and `a = c ↔ b = d`.
- `zero_mem_uIcc_of_sign_ne`: two nonzero reals of different signs bound an interval containing
  `0`.
- `sign_eq_of_same_band`: on one fibre, if `G ∣ F`, the real roots of `spec x F` are the values
  `ξ j x`, and `s, s'` are not roots and lie on the same side of every `ξ j x`, then
  `spec x G` has the same sign at `s` and `s'`. Otherwise the intermediate value theorem
  gives a root of `spec x G`, hence of `spec x F`, between `s` and `s'`, which would be some
  `ξ j x` separating them.

## Hypotheses

The section variables are: `Z` preconnected; each `ξ j` continuous on `Z` (`hcont`);
`j ↦ ξ j x` strictly increasing for `x ∈ Z` (`hmono`); the real roots of `spec x F` are the values
`ξ j x` for `x ∈ Z` (`hroots`); `G ∣ F` (`hGF`); and if `spec x0 G` vanishes at `ξ j x0` for some
`x0 ∈ Z`, then `spec x G` vanishes at `ξ j x` for `x ∈ Z` near `x0` (`hzero`). Each lemma below
assumes only those of these hypotheses that it lists in its `include` line.

## Results

- `sign_graph_eq` (uses `hZ`, `hcont`, `hzero`): `x ↦ sign ((spec x G).eval (ξ j x))` is constant
  on `Z`. It is locally constant within `Z`: where the value is zero by `hzero`, elsewhere by
  continuity (`continuous_eval_spec` composed with `ξ j`) and `eventually_sign_eq`; then
  `eq_of_locally_eq`.
- `exists_same_band` (uses `hmono`): if `s` is not one of the `ξ j x`, then over every `z ∈ Z`
  there is `s'` with `sign (s' - ξ j z) = sign (s - ξ j x)` for all `j`, chosen by
  `exists_between_finset` since the order of the sections is the same over `x` and `z`.
- `sign_band_eq` (uses `hZ`, `hcont`, `hmono`, `hroots`, `hGF`): if `s` is not one of the
  `ξ j x` and `sign (s - ξ j x) = sign (t - ξ j y)` for all `j`, then
  `sign ((spec x G).eval s) = sign ((spec y G).eval t)`. Choose, over each `z ∈ Z`, a point
  `c z` of the band (`exists_same_band`). By `sign_eq_of_same_band` the sign of `G` at any
  point of the band over `z` equals its sign at `c z`. The function
  `z ↦ sign ((spec z G).eval (c z))` is locally constant on `Z`: near `z0`, the fixed number
  `c z0` stays in the band over `z` by continuity of the sections, and `G` does not vanish at
  `(z0, c z0)`, so its sign at `(z, c z0)` is constant near `z0`. Hence it is constant on `Z`.
- `sign_eq_of_sign_sub_eq` (all hypotheses): if `sign (s - ξ j x) = sign (t - ξ j y)` for all `j`,
  then `sign ((spec x G).eval s) = sign ((spec y G).eval t)`. If `s = ξ j x` for some `j`, then
  `t = ξ j y` and `sign_graph_eq` applies; otherwise `sign_band_eq` applies.
