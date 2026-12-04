# Cylindrical decomposition over sign-invariant sets and adjacency of its sections

## Conventions

A point of `ℝ^(n+1)` is written `Fin.cons t x : Fin (n + 1) → ℝ`. Here `t` is the first
coordinate, called the fibre coordinate (the variable `X 0`), and `x : Fin n → ℝ` holds
the remaining coordinates, called the base. A polynomial `q ∈ MvPolynomial (Fin (n + 1)) ℝ`
is viewed as a polynomial in `X 0` over the polynomials in the base variables through
`MvPolynomial.finSuccEquiv ℝ n`. It is *quasi-monic in `X 0`* when this polynomial has
leading coefficient `C c` with `c ≠ 0`. The derivative with respect to the fibre variable
is `MvPolynomial.pderiv 0`.

## Statement

`Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyStatement`: let `Q` be
a finite family of real polynomials in `n + 1` variables. Assume every member of `Q` is
quasi-monic in `X 0`, and `pderiv 0 q ∈ Q` whenever `q ∈ Q` and `pderiv 0 q ≠ 0`. Then
there is a finite family `P'` of real polynomials in `n` variables with the following
property.

Let `Z ⊆ ℝ^n` be any preconnected set on which every member of `P'` has constant sign.
Then there are `l : ℕ` and functions `ξ : Fin l → (Fin n → ℝ) → ℝ` such that:

1. each `ξ j` is continuous on the closure of `Z`;
2. `j ↦ ξ j x` is strictly increasing for every `x ∈ Z`;
3. for every `x` in the closure of `Z` and every real `t`, some member of `Q` vanishes at
   `Fin.cons t x` exactly when `t = ξ j x` for some `j`;
4. each member of `Q` has the same sign at `Fin.cons s x` and `Fin.cons t y` whenever
   `x, y ∈ Z` and, for every `j`, `s - ξ j x` and `t - ξ j y` have the same sign. In
   other words, every member of `Q` has constant sign on each graph of a `ξ j` over `Z`
   and on each band of `Z × ℝ` between consecutive graphs, the two unbounded bands
   included.

The file states this proposition and does not prove it.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`). In Coste the fibre
variable is the last variable `Xₙ`; here it is `X 0`.

- Proposition 2.16 (printed p. 34, PDF p. 35), Proposition 2.18 (printed pp. 35–36),
  the definition of `PROJ` (printed p. 36, PDF p. 37) and Theorem 2.19 (printed p. 37,
  PDF p. 38). Over a connected `PROJ(Q)`-invariant set `C`, the real roots of the
  members of `Q` are given by continuous functions `ξ₁ < ⋯ < ξ_l` on `C`. The graphs and
  the bands they bound are `Q`-invariant. These are clauses 2, 4, and clause 3 at points
  of `C`, with `P' = PROJ(Q)`.
- Thom's lemma, Proposition 3.2 (printed p. 43, PDF p. 44), and Lemma 3.5 (printed
  pp. 44–46, PDF pp. 45–47). Lemma 3.5 assumes the family is quasi-monic and closed
  under derivation with respect to the fibre variable. Let `C' ⊆ closure C` be connected
  and `PROJ`-invariant. Part 1 says every `ξ_j` extends continuously to `C'` and the
  extension is one of the functions over `C'`. Part 2 says every function over `C'` is
  such an extension.

The proof of part 1 works at a single point `x'` of the closure. The values of `ξ_j`
near `x'` are bounded by the root bound for quasi-monic polynomials (Proposition 1.3).
Their limit points are roots satisfying the relaxed sign conditions of the derivatives,
so by Thom's lemma there is only one. The proof of part 2 also works at a single point:
a root of a member of `Q` there is a simple root of an iterated derivative in `Q`, so it
is a limit of roots over `C`. Clauses 1 and 3 state these pointwise conclusions on the
whole closure of `Z`, without a set `C'`.

These arguments use only the connectedness of the set and the continuity of roots, not
its semialgebraicity. The Lean statement therefore takes any preconnected
`P'`-sign-invariant set `Z`, and it asks only that some finite family `P'` exists.
