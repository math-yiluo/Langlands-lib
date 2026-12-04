# A shear makes finitely many nonzero real polynomials quasi-monic: proof

`Langlands.Topology.SemialgebraicTriangulation.quasiMonicShear` proves the Library
proposition `Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShearStatement`,
stated in the module `Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShear`:
for every finite family `P` of nonzero polynomials in
`MvPolynomial (Fin (n + 1)) ℝ` there is `a : Fin n → ℝ` such that, for every `p ∈ P`,
the polynomial `MvPolynomial.finSuccEquiv ℝ n (shear a p)` in `X 0` has leading
coefficient `C c` for some real `c ≠ 0`. The statement module is imported unchanged.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`). Quasi-monic
polynomials are defined in §3.1.2, printed p. 44 (PDF p. 45). The first paragraph of
the proof of Proposition 3.7, printed p. 47 (PDF p. 48), shows that after the shear
`v` the polynomial `Pᵢ(v(X))` is `Πᵢ(a₁, …, aₙ₋₁, 1) Xₙ^{dᵢ}` plus terms of lower degree
in `Xₙ`, where `Πᵢ` is the homogeneous part of highest degree `dᵢ` of `Pᵢ`, and that it
suffices to choose `a` with no `Πᵢ(a₁, …, aₙ₋₁, 1)` equal to zero. The Lean proof
follows this argument with the distinguished variable `X 0` in place of Coste's `Xₙ`,
and it also proves that such an `a` exists, a step Coste does not spell out.

## General lemmas

These are stated for commutative rings `R` and `S` with `[Algebra R S]`.

- `natDegree_prod_pow_le_and_coeff`: let `g i` be polynomials over `S` of degree at most
  one. For a finite set `s` and exponents `e`, the product `∏ i ∈ s, g i ^ e i` has
  degree at most `∑ i ∈ s, e i`, and its coefficient in that degree is
  `∏ i ∈ s, (g i).coeff 1 ^ e i`. The proof is induction on `s`, with Mathlib's
  `Polynomial.coeff_mul_add_eq_of_natDegree_le` and `Polynomial.coeff_pow_of_natDegree_le`.
- `natDegree_aeval_le_and_coeff`: suppose moreover that `(g i).coeff 1` is the constant
  `algebraMap R S (c i)`. Then for every `p : MvPolynomial σ R` of total degree `d`, the
  polynomial `aeval g p` has degree at most `d`, and its coefficient of `X ^ d` is
  `algebraMap R S (eval c (homogeneousComponent d p))`. The proof expands `aeval g p` as
  the sum over the support of `p` of `C (coeff m p) * ∏ i ∈ m.support, g i ^ m i`
  (`MvPolynomial.eval₂_eq`) and applies the previous lemma to every monomial: a monomial
  of degree `d` contributes `coeff m p * ∏ c i ^ m i`, and a monomial of smaller degree
  contributes nothing to the coefficient of `X ^ d`. This sum is the value at `c` of the
  homogeneous component of degree `d` (`MvPolynomial.homogeneousComponent_apply`).
- `eval_smul_homogeneousComponent`: `eval (r • x) (homogeneousComponent k p)` equals
  `r ^ k * eval x (homogeneousComponent k p)`, since every monomial of the component has
  degree `k` (`MvPolynomial.coeff_homogeneousComponent`).
- `homogeneousComponent_totalDegree_ne_zero`: the homogeneous component of degree
  `totalDegree p` of a nonzero `p` is nonzero. A monomial `m` in the support of `p`
  realizing the total degree (`Finset.exists_mem_eq_sup`) has the same nonzero
  coefficient in that component.

## The shear after `finSuccEquiv`

- `finSuccEquiv_shear`: `finSuccEquiv ℝ n (shear a p)` is
  `aeval (fun i => finSuccEquiv ℝ n (shearVariables a i)) p`
  (`MvPolynomial.comp_aeval_apply`, since `finSuccEquiv` is an `ℝ`-algebra map).
- `finSuccEquiv_shearVariables`: each `finSuccEquiv ℝ n (shearVariables a i)` has
  degree at most one in `X 0`, and its coefficient of `X 0` is the constant
  `C (Fin.cons 1 a i)`. Indeed `X 0` becomes `Polynomial.X`, and `X (j + 1) + C (a j) * X 0`
  becomes `Polynomial.C (C (a j)) * Polynomial.X + Polynomial.C (X j)`
  (`MvPolynomial.finSuccEquiv_X_zero`, `MvPolynomial.finSuccEquiv_X_succ` and
  `finSuccEquiv_C_real`).

So, by `natDegree_aeval_le_and_coeff` with `c = Fin.cons 1 a`, the polynomial
`finSuccEquiv ℝ n (shear a p)` has degree at most `d = totalDegree p` in `X 0`, and its
coefficient of `X 0 ^ d` is `C (h (1, a 0, …, a (n - 1)))`, where `h` is the homogeneous
component of degree `d` of `p`. This is Coste's formula.

## Choice of the shear

In the proof of `quasiMonicShear`, write `hₚ` for the homogeneous component of degree
`totalDegree p` of `p ∈ P`. Each `hₚ` is nonzero, so `X 0 * ∏ p ∈ P, hₚ` is a nonzero
polynomial, `MvPolynomial` over `ℝ` being a domain. Since `ℝ` is an infinite domain,
`MvPolynomial.funext` gives a point `x : Fin (n + 1) → ℝ` where this product does not
vanish; thus `x 0 ≠ 0` and `hₚ(x) ≠ 0` for every `p ∈ P`. Put
`a j = (x 0)⁻¹ * x (j + 1)`. Then `Fin.cons 1 a = (x 0)⁻¹ • x`, so by
`eval_smul_homogeneousComponent`

`hₚ(1, a) = (x 0)⁻¹ ^ totalDegree p * hₚ(x) ≠ 0`.

Take `c = hₚ(1, a)`. The coefficient of `X 0 ^ (totalDegree p)` in
`finSuccEquiv ℝ n (shear a p)` is `C c`, which is nonzero because `C` is injective. With
the degree bound, `Polynomial.natDegree_eq_of_le_of_coeff_ne_zero` shows that the degree
is exactly `totalDegree p`, so the leading coefficient is `C c`.
