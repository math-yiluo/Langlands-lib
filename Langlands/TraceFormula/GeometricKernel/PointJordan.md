# Jordan decomposition of rational points

The field and its group schemes share an arbitrary universe. The matrix tests in `IsSemisimpleSection` use finite ordinals as index types.

This module defines semisimple rational points and proves the existence (over an
algebraically closed field) and uniqueness (over any field of characteristic zero) of the
multiplicative Jordan decomposition of a rational point of an affine group scheme of finite
type.

## The definition

`IsSemisimpleSection s`: for every `r : ℕ` and every `ρ : MatrixRepresentation G (Fin r)`,
the matrix `ρ.rationalMatrix s` is semisimple (`Module.End.IsSemisimple` of
`Matrix.toLin'`). It is the semisimple counterpart of `IsUnipotentSection`
(`Langlands.TraceFormula.GeometricKernel.Classes`), which asks `ρ(u) - 1` to be nilpotent in
every matrix representation. Both follow the definition of semisimple and unipotent elements
of a linear algebraic group by their images in all finite-dimensional representations
(A. Borel, *Linear algebraic groups*, 2nd ed., GTM 126, §I.4).

## Matrix lemmas

- `fwdDiff_iter_matrix_pow`: the `m`-th forward difference of `k ↦ M ^ k` is
  `k ↦ (M - 1) ^ m * M ^ k`.
- `isNilpotent_sub_one_of_eval_pow`: if `M ^ k` is the value at `k` of one polynomial matrix
  `Φ` for every natural `k`, then `M - 1` is nilpotent. The `n`-th forward difference at `0`
  of a polynomial of degree below `n` vanishes
  (`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`), and that difference is `(M - 1) ^ n`.
- `semisimple_eq_of_mul_unipotent` (perfect field): if `S U = S' U'` with `S`, `S'`
  semisimple, `U`, `U'` unipotent, `S` commuting with `U` and `S'` with `U'`, then `S = S'`.
  Write `S U = S + S (U - 1)`: the second summand is nilpotent and commutes with `S`, so the
  additive Jordan–Chevalley uniqueness `Module.End.isNilpotent_isSemisimple_unique` applies.

## Points

- `IsUnipotentSection.map_of_hom` and `IsSemisimpleSection.map`: a homomorphism `f` preserves both
  properties, by restricting representations along `f` (`rationalMatrix_restrict`).
- `semisimple_unipotent_unique_of_injective` (perfect field): if one representation `ρ` is
  injective on rational points, then commuting decompositions `s u = s' u'` with `ρ(s)`,
  `ρ(s')` semisimple and `ρ(u)`, `ρ(u')` unipotent have `s = s'` and `u = u'`.
- `isUnipotentSection_of_isClosedSubgroup` (characteristic zero, `G` affine): a point that is
  unipotent in one closed embedding `ρ` is unipotent in every representation. The power family
  of `ρ(u)` (`exists_powerFamily`) is realized by an `F[t]`-point `y` of `G`
  (`exists_affinePoint_of_specializations`), whose specializations at natural `k` are `u ^ k`.
  In another representation `ρ'`, the powers of `ρ'(u)` are therefore the values of the
  polynomial matrix `ρ'(y)`, and `isNilpotent_sub_one_of_eval_pow` applies.
- `semisimple_unipotent_unique` (characteristic zero, `G` affine of finite type): uniqueness
  of the Jordan decomposition, from `semisimple_unipotent_unique_of_injective` with a closed
  embedding `ρ : G → GL_n` (`affineLinearEmbeddingStatement`).
- `exists_semisimple_mul_unipotent_point` (algebraically closed of characteristic zero, `G`
  affine of finite type): every rational point `g` is `s * u` with `s`, `u` commuting,
  `IsSemisimpleSection s` and `IsUnipotentSection u`. Take a closed embedding `ρ`.
  `JordanComponents.exists_expPoly_matrix` writes `ρ(g) = S U` and gives a matrix `Φ` over the
  exponential-polynomial algebra with values `S ^ a U ^ n`. `exists_expPoly_point` realizes
  `Φ` by a point `yG` of `G`. The specializations `(a, n) = (1, 0)` and `(0, 1)` are points
  `s` and `u` with `ρ(s) = S` and `ρ(u) = U`. The point `s` is semisimple in every
  representation by `isSemisimple_of_expEval_pow`, and `u` is unipotent by
  `isUnipotentSection_of_isClosedSubgroup`. The product and commutation identities hold
  after `ρ`, which is injective on rational points.
