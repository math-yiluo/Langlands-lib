# Commutativity of the spherical Hecke algebra of `GL_n` over the completions of a number field

Module `Langlands.TraceFormula.GeneralLinearLocalHeckeCommutative`.

## Statements

General transport and dichotomy, for topological groups `G`, `H` with Haar measures:

* `Hecke.HeckeAlgebra.Corner.mul_comm_of_pullback`: let `e : G ≃ₜ* H` be measure preserving
  for `μ` and `ν`, and let `K ≤ G` be the preimage of the compact open subgroup `L ≤ H`. If the
  Hecke algebra `Corner ν L` is commutative, so is `Corner μ K`.
* `Hecke.finrank_fixedVectors_eq_zero_or_one_of_corner_comm`: if `Corner μ N` is commutative and
  `ρ` is an irreducible smooth representation of `G` whose space of `N`-fixed vectors is finite
  dimensional, that space has dimension `0` or `1`.

Integral matrices over a valued field `F` with valuation `v`:

* `GeneralLinear.Iwasawa.integralRange_eq_integralSubgroup`: the image
  `GeneralLinear.Iwasawa.integralRange v m` of `GL_m` of the valuation ring equals
  `GeneralLinearGroup.integralSubgroup (Fin m) v.integer`, the group of invertible matrices `g`
  such that `g` and `g⁻¹` have entries in the valuation ring.

For a number field `E`, a finite place `p` and `E_p = FiniteCompletion E p`:

* `TraceFormula.exists_isUniformizingElement_finiteCompletion`: `E_p` has a uniformizing element
  (`GeneralLinear.Iwasawa.IsUniformizingElement`) for its valuation `Valued.v`.
* `TraceFormula.corner_mul_comm_generalLinear_finiteCompletion`: for a regular Haar measure on
  the matrix group `GL_n(E_p)` and a compact open subgroup `K` whose elements are the matrices
  of `GeneralLinearGroup.integralSubgroup (Fin n) O_p`, the Hecke algebra `Corner μ K` is
  commutative.
* `TraceFormula.corner_mul_comm_placeGroupPoints_generalLinear`: the same for the points
  `PlaceGroupPoints E GL_n p` of the group scheme `GL_n` over `E`, a regular Haar measure on
  them and a compact open subgroup `U` with underlying subgroup
  `TraceFormula.glIntegralSubgroup E n p`.
* `TraceFormula.finrank_fixedVectors_glIntegralSubgroup`: for such `U`, the space of `U`-fixed
  vectors of an irreducible admissible representation of `PlaceGroupPoints E GL_n p` has
  dimension `0` or `1`.

## Proofs

`mul_comm_of_pullback`: the pullback of functions along `e` is a surjective algebra
homomorphism `Corner ν L → Corner μ K` (`Hecke.HeckeAlgebra.Corner.pullback`,
`pullback_surjective`), and a surjective image of a commutative algebra is commutative.

`finrank_fixedVectors_eq_zero_or_one_of_corner_comm`: if the fixed space is zero its dimension is
`0`; otherwise `Hecke.finrank_fixedVectors_eq_one_of_corner_comm` gives dimension `1`.

`integralRange_eq_integralSubgroup`: a matrix in the image has integral entries, and so does
its inverse, the image of the inverse. Conversely, if `g` and `g⁻¹` have integral entries, the
two matrices of entries over the valuation ring are inverse to each other, because the
entrywise inclusion of matrices is injective and multiplicative; they define an invertible
matrix over the valuation ring with image `g`.

`exists_isUniformizingElement_finiteCompletion`: an element `π ∈ E` of `p`-adic valuation
`exp(-1)` (`IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer`) has the same
valuation in `E_p`, which is less than `1`, and every nonzero `x ∈ E_p` has valuation
`exp(log v(x)) = v(π) ^ (-log v(x))`.

`corner_mul_comm_generalLinear_finiteCompletion`: by the two preceding results the elements of
`K` are those of `integralRange Valued.v n`, and
`Hecke.HeckeAlgebra.Corner.mul_comm_of_integralRange` applies.

`corner_mul_comm_placeGroupPoints_generalLinear`: apply `mul_comm_of_pullback` to the
homeomorphism `TraceFormula.localGLHomeomorph E n p` from the points of the group scheme to the
matrix group, with the image measure (a regular Haar measure) and the open subgroup
`GeneralLinearGroup.integralOpenSubgroup` of integral matrices, which is compact because `O_p`
is; `glIntegralSubgroup` is by definition its preimage.

`finrank_fixedVectors_glIntegralSubgroup` combines the commutativity with the dichotomy.

## Origin

Commutativity of the spherical Hecke algebra of `GL_n` over a nonarchimedean local field is
classical (Gelfand's trick with the transpose and the Cartan decomposition; see Macdonald,
*Symmetric functions and Hall polynomials*, V.(2.3)–(2.4)); the consequence that an irreducible
admissible representation has at most a line of `GL_n(O_p)`-fixed vectors is the standard
uniqueness of the spherical vector. The module instantiates
`Langlands.Representation.Hecke.IntegralCornerCommutative` for the completions of a number field
and transports the result to the points of the group scheme `GL_n`, the form in which the local
components of automorphic representations occur in the Library.
