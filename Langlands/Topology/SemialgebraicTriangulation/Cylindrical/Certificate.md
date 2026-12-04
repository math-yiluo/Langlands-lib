# Polynomial certificates for the number of distinct complex roots

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Certificate`. For a
polynomial `F : (MvPolynomial (Fin n) ℝ)[X]` with constant nonzero leading coefficient it
constructs polynomials `cert F s` in the base variables whose zero sets describe the number
of distinct complex roots of the specializations `spec x F`. These certificates form the family
`P'` in the proof of `Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyStatement`.

## Role and origin

In M. Coste, *An introduction to semialgebraic geometry* (Section 2.3, the definition of
`PROJ` and Proposition 2.16), the number of distinct complex roots of the fibre polynomials is
controlled by the signs of subresultant coefficients of the polynomial and its derivative. Over a
field of characteristic zero the number of distinct roots of `f` is `deg f - deg gcd(f, f')`,
and this module detects it by a different, elementary linear-algebra criterion: the existence of
a nontrivial relation `u * f + v * f' = 0` with `deg u, deg v ≤ s`. Only the zero set of each
certificate is used, never its sign.

## Definitions

- `certMat f s R`: for `f` over a commutative ring, the matrix with rows `Fin R` and columns
  `Fin (s + 1) ⊕ Fin (s + 1)` whose column `inl a` holds the coefficients of `X ^ a * f` and whose
  column `inr b` holds those of `X ^ b * f'`, truncated to the indices `< R`. Applied to the
  coefficient vector of a pair `(u, v)` it gives the coefficients of `u * f + v * f'`
  (`mulVec_certMat`, using `polyOf w = ∑ a, C (w a) * X ^ a`).
- `nroots x F`: the number of distinct complex roots of `spec x F`, that is
  `((spec x F).map Complex.ofRealHom).roots.toFinset.card`.
- `cert F s`: the Gram determinant `det ((certMat F s R)ᵀ * certMat F s R)` with
  `R = F.natDegree + s + 1`, an element of `MvPolynomial (Fin n) ℝ`.

## Results

- `exists_ker_certMat_iff`: over a field, if `deg f + s < R`, then `certMat f s R` has a nonzero
  kernel vector if and only if there are `u, v` of degree `≤ s`, not both zero, with
  `u * f + v * f' = 0`. Truncation loses nothing because `u * f + v * f'` has degree
  `≤ s + deg f`.
- `exists_rel_iff_card_roots_le`: over an algebraically closed field of characteristic zero, for
  `f ≠ 0`, such a relation exists if and only if `f` has at most `s` distinct roots.
  If the relation holds then `v ≠ 0` and `f ∣ f' * v`, so every root of `f` is a root of `v`
  (Mathlib's `isRoot_of_isRoot_of_dvd_derivative_mul`), and the number of distinct roots is at
  most `deg v ≤ s`. Conversely, with `v = ∏ (X - a)` over the distinct roots `a` of `f`, Mathlib's
  `Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul` gives `f' * v = f * g`, and `u = -g` has
  degree at most `s` by comparing the degrees of `f * g` and `f' * v` (`deg v ≤ s`).
- `exists_ker_real_iff_complex`: a real matrix has a nonzero real kernel vector if and only if its
  complexification has a nonzero complex one (take the real or the imaginary part).
- `exists_ker_iff_det_gram`: a real matrix `M` has a nonzero kernel vector if and only if
  `det (Mᵀ * M) = 0`, since `Mᵀ * M` and `M` have the same kernel
  (`Matrix.ker_mulVecLin_transpose_mul_self`) and `Matrix.exists_mulVec_eq_zero_iff`.
- `eval_cert`: evaluating `cert F s` at `x` gives the Gram determinant of
  `certMat (spec x F) s R` (`certMat_map`, `RingHom.map_det`).
- `eval_cert_eq_zero_iff`: if `LcConst F`, then `eval x (cert F s) = 0 ↔ nroots x F ≤ s`.
  The chain of equivalences above applies because `spec x F` and its complexification have degree
  `F.natDegree`.
- `nroots_le`: `nroots x F ≤ F.natDegree`.
- `nroots_eq_of_cert`: if, for every `s ≤ F.natDegree`, `cert F s` vanishes at `x` exactly when it
  vanishes at `y`, then `nroots x F = nroots y F`.
