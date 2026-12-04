# A linear change of variables making polynomials quasi-monic

This file defines the shear of real polynomials in `X 0, …, X n` and states that a
suitable shear makes any finite family of nonzero polynomials quasi-monic in `X 0`.

## Definitions

- `shearVariables a` is the family of polynomials `X 0` and `X (j + 1) + a j * X 0`
  (`j : Fin n`), for a parameter `a : Fin n → ℝ`.
- `shear a` is the `ℝ`-algebra endomorphism `MvPolynomial.aeval (shearVariables a)` of
  `MvPolynomial (Fin (n + 1)) ℝ`. It substitutes `X (j + 1) + a j * X 0` for `X (j + 1)`
  and keeps `X 0`. Evaluating `shear a p` at a point `x` gives `p` at the point
  `(x 0, x 1 + a 0 * x 0, …, x n + a (n - 1) * x 0)`, which is the image of `x` under an
  invertible linear map of `ℝ^(n+1)`.

## Statement

`QuasiMonicShearStatement`: let `P` be a finite family of nonzero polynomials in
`MvPolynomial (Fin (n + 1)) ℝ`. Then there is `a : Fin n → ℝ` such that for every
`p ∈ P` the polynomial `MvPolynomial.finSuccEquiv ℝ n (shear a p)` has leading
coefficient `C c` with `c ≠ 0`. Here `finSuccEquiv` views a polynomial as a polynomial in
`X 0` over the polynomials in `X 1, …, X n`. So every sheared member of `P` is
quasi-monic in `X 0`.

The file states this proposition and does not prove it.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`):

- printed p. 44 (PDF p. 45), §3.1.2, defines quasi-monic: a nonzero polynomial in
  `R[X₁, …, Xₙ]` is quasi-monic with respect to `Xₙ` if its leading coefficient in `Xₙ`
  is a constant;
- the proof of Proposition 3.7, printed p. 47 (PDF p. 48), opens with the shear
  `v(X₁, …, Xₙ) = (X₁ + a₁Xₙ, …, Xₙ₋₁ + aₙ₋₁Xₙ, Xₙ)`. If `Πᵢ` is the homogeneous part of
  highest degree `dᵢ` of `Pᵢ`, then `Pᵢ(v(X)) = Πᵢ(a₁, …, aₙ₋₁, 1) Xₙ^{dᵢ}` plus terms of
  lower degree in `Xₙ`. It therefore suffices to choose `a` with every
  `Πᵢ(a₁, …, aₙ₋₁, 1)` nonzero.

In Coste the distinguished variable is the last one, `Xₙ`. In the Lean statement it is
the first one, `X 0`, which matches `MvPolynomial.finSuccEquiv`. The shear is relabelled
to match.
