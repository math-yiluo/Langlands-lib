# Continuous ordered real roots over a set with a constant number of complex roots

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.OverBase`. Its main result
`exists_sections` is the analogue, for an arbitrary preconnected set of base points, of
Proposition 2.16 of M. Coste, *An introduction to semialgebraic geometry* (printed p. 34): over
a connected set on which the fibre polynomial has constant degree and a constant number of
distinct complex roots, its real roots are given by continuous functions `ξ₁ < ⋯ < ξ_l`. Here
the degree is constant because the leading coefficient is a nonzero constant (`LcConst`), and
semialgebraicity plays no role. The proof follows Coste's argument, with the root attraction of
`Cylindrical.RootAttraction` in place of the continuity of roots CR, and adds the persistence of
zeros of a factor along the sections (clause 4 below), which replaces the constancy of
multiplicities in Coste's statement.

## Definitions

- `cRoots F x : Finset ℂ` and `rRoots F x : Finset ℝ` (`abbrev`s): the distinct complex roots of
  `specC x F` and the distinct real roots of `spec x F`. Under `LcConst F`, membership is
  vanishing (`mem_cRoots`, `mem_rRoots`), and a real number lies in `rRoots F x` exactly when
  its image lies in `cRoots F x` (`ofReal_mem_cRoots`).
- `GoodRadius F x0 r`: `r > 0`, distinct points of `cRoots F x0` are at distance at least `2 r`,
  and every non-real point of `cRoots F x0` is at distance at least `r` from the real axis
  (`|α.im| ≥ r`). Such radii exist (`exists_goodRadius`, as the conditions hold for all small
  positive `r`), can be shrunk (`GoodRadius.mono`), and separate the real roots
  (`GoodRadius.rsep`).

## Matching of roots

Fix `x0 ∈ Z` and assume `nroots x F = nroots x0 F` for all `x ∈ Z`, and `GoodRadius F x0 r`.

- `eventually_cmatch`: for `x ∈ Z` near `x0`, every root at `x0` has a root at `x` within `r`,
  every root at `x` is within `r` of a root at `x0`, and each disc of radius `r` about a root at
  `x0` contains only one root at `x`. Root attraction (`eventually_exists_root_near`) for each of
  the finitely many roots at `x0` gives the first property near `x0`; on `Z` the numbers of
  distinct roots agree, so `matching_of_card` gives the other two.
- `eventually_rmatch`: the same statement for real roots. The root `β` at `x` near a real root
  `a` at `x0` is real: its conjugate is also a root within `r` of `a`, hence equals `β`. A real
  root at `x` within `r` of a root `α` at `x0` forces `α` to be real, since non-real roots at
  `x0` are at distance at least `r` from the real axis.
- `ordered_match`: if `A` is `2 r`-separated with `A.card = k` and the points of `B` are matched
  with those of `A` within `r` as above, then `B.card = k` and the increasing enumerations
  (`Finset.orderEmbOfFin`) of `A` and `B` are `r`-close term by term. The chosen partners of the
  increasing enumeration of `A` are strictly increasing (separation) and exhaust `B`, so they
  form the increasing enumeration of `B` (`Finset.orderEmbOfFin_unique`).
- `eq_of_locally_eq`: a function that is locally constant within a preconnected set is constant
  on it (the indicator of one value is continuous into `Bool`, then `IsPreconnected.constant`).

## Main result

`exists_sections`: let `LcConst F`, `Z` preconnected, and `nroots x F = nroots y F` for
`x, y ∈ Z`. Then there are `l` and `ξ : Fin l → (Fin n → ℝ) → ℝ` such that

1. each `ξ j` is continuous on `Z`;
2. `j ↦ ξ j x` is strictly increasing for `x ∈ Z`;
3. for `x ∈ Z`, the real roots of `spec x F` are exactly the values `ξ j x`;
4. (persistence of zeros of factors) if `G ∣ F` with `LcConst G`, `x0 ∈ Z` and
   `(spec x0 G).eval (ξ j x0) = 0`, then `(spec x G).eval (ξ j x) = 0` for all `x ∈ Z` near `x0`.

Proof. For empty `Z` take `l = 0`. Otherwise the number of real roots is locally constant on `Z`
by `eventually_rmatch` and `ordered_match`, hence constant, equal to `l` (`eq_of_locally_eq`).
Define `ξ j x` as the `j`-th real root of `spec x F` in increasing order when there are `l` of
them (and `0` otherwise). Continuity at `x0 ∈ Z` follows from `ordered_match` with radius
`min ε r0`; the strict monotonicity and clause 3 come from `Finset.orderEmbOfFin`. For clause 4,
root attraction for `G` at the real root `ξ j x0` gives a complex root `γ` of `specC x G`
within `r` of `ξ j x0`; `γ` is also a root of `specC x F` because `G ∣ F`, and so is `ξ j x`,
which is within `r` of `ξ j x0` by continuity. By the uniqueness part of `eventually_cmatch`,
`γ = ξ j x`, so `G` vanishes at `ξ j x`.
