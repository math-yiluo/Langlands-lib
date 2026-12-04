# Extension of the root sections to the closure of the base set

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Closure`. For a family `Q` of
quasi-monic polynomials closed under `∂/∂X 0` and root sections `ξ` of the product of its members
over a base set `Z`, it shows that each section has a limit at every point of the closure of `Z`,
and that the limits are exactly the roots of the members of `Q` there. This is the pointwise
content of parts 1 and 2 of Lemma 3.5 of M. Coste, *An introduction to semialgebraic geometry*
(printed pp. 44–46), and the proofs follow Coste's: local boundedness by a root bound, uniqueness
of cluster points by Thom's lemma, and a sign change at a simple root of an iterated derivative.

## General lemmas

- `MapClusterPt.prod_of_tendsto`: if `a` is a cluster point of `u` along `f` and `v` tends to
  `b`, then `(a, b)` is a cluster point of `x ↦ (u x, v x)`.
- `mem_of_mapClusterPt_of_eventually`: a cluster point of a function that eventually lies in a
  closed set lies in it.
- `zero_mem_uIcc_of_mul_neg`: `u * w < 0` implies `0 ∈ [u, w]`.
- `eventually_sign_change`: a real polynomial `g` with `g(t) = 0` and `g'(t) ≠ 0` satisfies
  `g(t - δ) * g(t + δ) < 0` for all small `δ > 0` (write `g = (X - t) * h` with `h(t) ≠ 0`).

## Root bound and the product polynomial

- `eventually_roots_bounded`: if `LcConst F`, then for every `x0` there is `M` with all real roots
  of `spec x F` in `[-M, M]` for `x` near `x0`. By Cauchy's bound
  (`Polynomial.IsRoot.norm_lt_cauchyBound`) every root is bounded by
  `B x = (∑_{i < deg F} |eval x (F.coeff i)|) / |c| + 1`, which is continuous in `x`; take
  `M = B x0 + 1`. This replaces the bound of Proposition 1.3 used by Coste.
- `prodFib Q` (an `abbrev`): the product `∏ q ∈ Q, finSuccEquiv ℝ n q`. Its specialization at
  `x` vanishes at `t` exactly when some `fib x q`, `q ∈ Q`, does
  (`eval_spec_prodFib_eq_zero_iff`), and every `finSuccEquiv ℝ n q` with `q ∈ Q` divides it
  (`dvd_prodFib`).
- `iterate_pderiv_mem`: if `Q` is closed under `pderiv 0` (apart from `0`), every iterated
  derivative `(pderiv 0)^[k] q` of a member is `0` or a member.

## Hypotheses

The section variables are: every member of `Q` satisfies `LcConst` (`hQ`); `Q` is closed under
`pderiv 0` apart from `0` (`hQd`); for `x ∈ Z` the real roots of `spec x (prodFib Q)` are the
values `ξ j x` (`hroots`); and every member of `Q` has constant sign on each graph of a `ξ j` over
`Z` (`hsign`). Neither connectedness of `Z` nor continuity of the `ξ j` is assumed here.

## Results

- `exists_tendsto`: for `x0` in the closure of `Z`, `ξ j` has a limit along `𝓝[Z] x0`.
  Pick `z ∈ Z` and `q ∈ Q` with `fib z q` vanishing at `ξ j z`, and let `σ k` be the sign of the
  `k`-th derivative of `fib z q` at `ξ j z`; then `σ 0 = 0`. By `hsign` and
  `iterate_pderiv_mem`, the `k`-th derivative of `fib x q` has sign `σ k` at `ξ j x` for all
  `x ∈ Z` (the zero derivatives trivially). Near `x0` the values `ξ j x` lie in a compact interval
  (`eventually_roots_bounded` for `prodFib Q`), so cluster points exist, and every cluster point
  `a` lies in `thomSet (fib x0 q) σ`: the relaxed sign conditions are closed
  (`isClosed_relSign`) and `(t, x) ↦ (derivative^[k] (fib x q)).eval t` is continuous. Since
  `fib x0 q ≠ 0` and `σ 0 = 0`, `thomSet_subsingleton` gives a unique cluster point, hence
  convergence (`IsCompact.tendsto_nhds_of_unique_mapClusterPt`).
- `roots_closure`: for `x0` in the closure of `Z` and real `t`, some member of `Q` has `fib x0 q`
  vanishing at `t` if and only if `t = extendFrom Z (ξ j) x0` for some `j`, where `extendFrom`
  is Mathlib's extension by limits.
  - If `fib x0 q` has a root `t` of multiplicity `m ≥ 1`, then `p = (pderiv 0)^[m - 1] q` has
    `t` as a simple root of `fib x0 p` (`lt_rootMultiplicity_iff_isRoot_iterate_derivative`),
    so `p ≠ 0` and `p ∈ Q`. If no limit equals `t`, choose `δ > 0` smaller than every
    `|extendFrom Z (ξ j) x0 - t|` with `fib x0 p` taking opposite signs at `t ± δ`
    (`eventually_sign_change`). For `x ∈ Z` near `x0`, `fib x p` still takes opposite signs at
    `t ± δ` and every `ξ j x` is farther than `δ` from `t`. The intermediate value theorem gives
    a root `s ∈ [t - δ, t + δ]` of `fib x p`, hence of `spec x (prodFib Q)`, so `s = ξ i x` for
    some `i` by `hroots`, a contradiction.
  - Conversely, `(spec x (prodFib Q)).eval (ξ j x) = 0` on `Z`, and passing to the limit by
    joint continuity (`continuous_eval_spec`) gives `(spec x0 (prodFib Q)).eval` of the limit
    equal to `0`, so some member of `Q` vanishes there.
