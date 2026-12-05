# The positive points of a central split torus of `GL_n` are positive scalars

The module `Langlands.TraceFormula.GeneralLinearPositiveScalars` describes the image of the
positive points of a central split torus in the adelic points of `GL_n`.

## Setting

`F` is a number field, `n : ℕ`, `T` a commutative group scheme over `F` with an isomorphism
`e : T ≅ splitTorus I` (`I` finite), and `iT : T → GL_n` a central morphism (`IsCentral iT`).
`intrinsicSubgroup F T` (`A_T`) is the group of adelic points of `T` all of whose characters take
values in the positive real ideles `PositiveRealIdeles.full F` (the same positive real at every
infinite place, `1` at every finite place), and `positivePointMap F GL_n T iT` sends it to the
adelic points of `GL_n`.

## Results

- `det_adelicHomeomorph_positivePointMap`: the determinant of the matrix of `iT(a)` is the value
  at `a` of the character `det ∘ iT` (`characterRestrict`).
- `exists_full_eq_det_positivePointMap`: this determinant is a positive real idele.
- `exists_scalar_eq_positivePointMap`: `iT(a)` is a scalar matrix, since it is central
  (`positivePointMap_commute`, `Matrix.GeneralLinearGroup.center_eq_range_scalar`).
- `preconnectedSpace_intrinsicSubgroup`: `A_T` is connected, being homeomorphic to `ℝ^I`
  (`positiveLogCoordinateEquiv`).
- `eq_of_pow_eq_one_of_preconnected`: a continuous function on a connected space with values
  `n`-th roots of unity in a field (`n > 0`) is constant, the roots forming a finite set.
- `exists_positiveScalar_eq_positivePointMap` (for `n > 0`): the scalar of `iT(a)` is
  `PositiveRealIdeles.full F t` for some `t > 0`. Let `z(a)` be the scalar. Then `z(a)^n` is a
  positive real idele. At a finite place the component of `z(a)` is an `n`-th root of unity,
  depending continuously on `a`, hence constant, equal to its value `1` at `a = 1`. At an infinite
  place `w`, `z(a)_w^n` is the positive real `s(a)`; the phase `z(a)_w / |z(a)_w|` (in `ℂ` through
  `extensionEmbedding w`) is an `n`-th root of unity, hence `1`, and `|z(a)_w|` is the positive
  `n`-th root of `s(a)`, the same at every infinite place.
- `positiveScalar`, `positiveScalar_spec`, `positiveScalarHom`, `continuous_positiveScalar`: the
  positive real `t(a)`, a continuous homomorphism `A_T → ℝ≥0ˣ` (uniqueness from
  `scalar_full_injective`).
- `positiveScalarPreimage` and `positiveScalar_positiveScalarPreimage`: under the decomposition
  `G(𝔸) = A_T · G(𝔸)¹` (`normOneDecompositionMulEquiv`, which needs the character restriction of
  `iT` injective with image of finite index), the positive factor of the scalar matrix of
  `full F t` has scalar `full F t`. Its norm-one factor is the scalar matrix of `full F (t(a)⁻¹ t)`,
  whose determinant has idelic norm `(t(a)⁻¹ t)^{[F:ℚ] n}` (`determinantNorm_scalar_full`,
  `absoluteValue_full`); norm one forces `t(a) = t`.
- `positiveScalar_injective` (from `positivePointMap_injective`) and the resulting isomorphism of
  topological groups `positiveScalarEquiv : A_T ≃ₜ* ℝ≥0ˣ`, with
  `adelicHomeomorph_positivePointMap_eq`: the matrix of `iT(a)` is the scalar matrix of
  `full F (positiveScalarEquiv a)`.

This makes explicit, for `GL_n`, the identification of the positive points of the centre with
`ℝ_{>0}` embedded diagonally at the infinite places, used to compare the averages over the
positive points in the trace formulas of `GL_m` over `L` and of `GL_{ml}` over `K`
(Henniart–Herb 1995, 7.2–7.3 work with fixed central characters instead).
