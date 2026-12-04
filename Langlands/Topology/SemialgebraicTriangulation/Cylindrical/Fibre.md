# Fibre polynomials of a polynomial in `X 0, …, X n`

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Fibre`. It sets up the
one-variable polynomials used throughout the proof of
`Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyStatement`: a point of
`ℝ^(n+1)` is `Fin.cons t x` with fibre coordinate `t` and base point `x : Fin n → ℝ`.

## Definitions

- `spec x P : ℝ[X]` (an `abbrev`): for `P : (MvPolynomial (Fin n) ℝ)[X]`, a polynomial in one
  variable whose coefficients are polynomials in the base variables, the polynomial
  `P.map (MvPolynomial.eval x)` obtained by evaluating every coefficient at `x`.
- `fib x q : ℝ[X]` (an `abbrev`): for `q : MvPolynomial (Fin (n + 1)) ℝ`, the fibre polynomial
  `spec x (finSuccEquiv ℝ n q)`, the polynomial in `X 0` obtained by specializing the other
  variables at `x`.
- `LcConst P`: the leading coefficient of `P` is `MvPolynomial.C c` for some real `c ≠ 0`.
  For `P = finSuccEquiv ℝ n q` this is exactly the quasi-monicity hypothesis of
  `CylindricalAdjacencyStatement` (the two propositions are definitionally equal).

## Results

- `eval_cons_eq_eval_fib`: `eval (Fin.cons t x) q = (fib x q).eval t`, from Mathlib's
  `MvPolynomial.eval_eq_eval_mv_eval'`.
- `finSuccEquiv_pderiv_zero`: `finSuccEquiv` turns `pderiv 0` into `Polynomial.derivative`.
  Proved by induction on `q` (`MvPolynomial.induction_on`); the step `q * X i` splits into
  `i = 0` (`finSuccEquiv_X_zero`) and `i = j.succ` (`finSuccEquiv_X_succ`).
  Consequences: `fib_pderiv` and `fib_iterate_pderiv` (`fib x ((pderiv 0)^[k] q)` is the
  `k`-th derivative of `fib x q`), and `fib_prod` (`fib` is multiplicative over a `Finset`).
- `LcConst.mul`, `lcConst_one`, `lcConst_prod`: products of polynomials with constant nonzero
  leading coefficient have the same property (`leadingCoeff_mul` over the domain
  `MvPolynomial (Fin n) ℝ`).
- `LcConst.lc_spec_ne_zero`, `LcConst.natDegree_spec`, `leadingCoeff_spec`,
  `LcConst.spec_ne_zero`: under `LcConst P` with constant `c`, every specialization `spec x P`
  has the same degree as `P`, leading coefficient `c`, and is nonzero.
- `continuous_eval_spec`: `(t, x) ↦ (spec x P).eval t` is jointly continuous, written as a
  finite sum `∑ i, eval x (P.coeff i) * t ^ i`; `continuous_eval_fib` is the case
  `P = finSuccEquiv ℝ n q`, and `continuous_evalC_spec` is continuity in `x` of the value at a
  fixed complex number of the complexified specialization.
