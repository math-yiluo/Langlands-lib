# Integral norms in centralizers of unitary elements

The module `Langlands.TraceFormula.UnitaryIntegralNorm` proves the norm hypothesis `hnorm` of
`isTwistedCosetCondition_unitaryIntegral` (see
[the integral coset condition on a unitary group](UnitaryIntegralCoset.md)) when the involution
acts on the scalars of `O` by a ring automorphism `c` with `τ - c(τ)` a unit for some `τ ∈ O`.
It combines the result into the coset condition
`isTwistedCosetCondition_unitaryIntegral_of_isUnit_sub`.

## Setting

`F` is a field, `n : ℕ`, `O` a subring of `F` and `γ` an `n × n` matrix over `F`. In the
second and third parts `k` is a commutative ring with `F` a `k`-algebra, and
`σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) F)` is a `k`-linear involution of `M_n(F)`
reversing products, `σ(xy) = σ(y) σ(x)`. Its unitary group is `U = σ.unitary`, the units with
`x σ(x) = 1`.

## The integral centralizer

- `integralCentralizer O γ` is the subring `M_n(O) ∩ Z(γ)` of `M_n(F)`: the matrices with
  entries in `O` that commute with `γ` (`Subring.matrix` meets `Subring.centralizer`).
  `mem_integralCentralizer`: `x` belongs to it iff all entries of `x` lie in `O` and
  `γ x = x γ`.
- `commute_of_mem_integralCentralizer`: if the characteristic polynomial of `γ` is separable,
  any two elements of `integralCentralizer O γ` commute. This is
  `KottwitzLocal.commute_of_separable_charpoly`: a matrix with separable characteristic
  polynomial has distinct eigenvalues over an algebraic closure, so its commutant is
  commutative.
- `integralCentralizerCommRing O hγ` is the resulting commutative ring structure on
  `integralCentralizer O γ`.
- `integralCentralizerScalar O γ : O →+* integralCentralizer O γ` sends `a` to the scalar
  matrix `a · 1` (`integralCentralizerScalar_apply`). With the commutative ring structure it
  makes `integralCentralizer O γ` an `O`-algebra.
- `moduleFinite_integralCentralizer`: if `O` is noetherian and the characteristic polynomial of
  `γ` is separable, `integralCentralizer O γ` is a finite `O`-module for this algebra structure.
  Proof: reading off the entries is an injective `O`-linear map to `Fin n → Fin n → O`; the
  scalar action `a • x = (a · 1) x` multiplies each entry by `a` (`Matrix.diagonal_mul`). A
  submodule of a finite module over a noetherian ring is finite
  (`Module.Finite.of_injective`).

## The involution on the centralizer

Let `σ` preserve `M_n(O)` (hypothesis `hσO`: if all entries of `x` lie in `O`, so do all entries
of `σ(x)`) and let `γ σ(γ) = 1`.

- `map_mem_integralCentralizer`: `σ` maps `integralCentralizer O γ` to itself. If `γ x = x γ`,
  applying `σ` gives `σ(x) σ(γ) = σ(γ) σ(x)`, and `σ(γ) = γ⁻¹` turns this into
  `γ σ(x) = σ(x) γ`.
- `integralCentralizerInvolution hγ hσO hγσ` is `σ` restricted to `integralCentralizer O γ`,
  as a ring automorphism (`integralCentralizerInvolution_apply`). It is multiplicative there
  because `σ(xy) = σ(y) σ(x)` and the centralizer is commutative.
- `isUnitNormSurjective_integralCentralizer`: let `O` be a noetherian local ring, complete for
  its maximal ideal, with finite residue field. Let the characteristic polynomial of `γ` be
  separable, let `c : O ≃+* O` satisfy `σ(a · 1) = c(a) · 1` for all `a ∈ O` (hypothesis `hc`),
  and let `τ ∈ O` with `τ - c(τ)` a unit. Then every `σ`-fixed unit of
  `integralCentralizer O γ` is `σ(w) w` for a unit `w` of `integralCentralizer O γ`.

  Proof: apply `isUnitNormSurjective_of_moduleFinite` of
  [`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md) to the involution `s` of the
  finite commutative `O`-algebra `B = integralCentralizer O γ`. By `hc`, `s` maps the scalar
  `a · 1` to `c(a) · 1`. A ring automorphism of the local ring `O` preserves its maximal ideal
  `𝔪` (`isUnit_map_iff`), so `s` maps the images of the elements of `𝔪` into `𝔪 B` and hence
  preserves `𝔪 B` (`map_mem_map_of_map_algebraMap_mem`). The scalar `τ · 1` satisfies
  `τ · 1 - s(τ · 1) = (τ - c(τ)) · 1`, a unit of `B`.

## The unitary coset condition

- `units_mem_integralSubgroup_of_map_mem`: if `σ` preserves `M_n(O)`, it maps `GL_n(O)` to
  itself, since `σ(g)⁻¹ = σ(g⁻¹)`.
- `mul_eq_mul_of_mem_twistedCentralizer`: an element `v` of the centralizer
  `twistedCentralizer (MonoidHom.id _) γ` of `γ` in `GL_n(F)`, defined by `v⁻¹ γ v = γ`,
  satisfies `γ v = v γ` as matrices.
- `exists_norm_of_mem_twistedCentralizer`: let `O` be a noetherian local ring, complete for its
  maximal ideal, with finite residue field, let `γ ∈ U ∩ GL_n(O)` have characteristic polynomial
  separable over `O` (stated as in `isTwistedCosetCondition_unitaryIntegral`, through
  `integralMatrixOf`), let `σ` preserve `M_n(O)` and satisfy `hc` for `c : O ≃+* O`, and let
  `τ - c(τ)` be a unit for some `τ ∈ O`. Then every `σ`-fixed `u ∈ Z(γ) ∩ GL_n(O)` equals
  `σ(w) w` for some `w ∈ Z(γ) ∩ GL_n(O)`. This is the hypothesis `hnorm` of
  `isTwistedCosetCondition_unitaryIntegral`, in the same form.

  Proof: the characteristic polynomial of `γ` over `F` is the image of the one over `O`
  (`integralMatrixOf_map`, `Matrix.charpoly_map`), hence separable. Unitarity gives
  `γ σ(γ) = 1` (`AlgebraInvolution.mem_unitary_iff`). The matrices `u` and `u⁻¹` lie in
  `integralCentralizer O γ`, so `u` is a `σ`-fixed unit there; the unit `w` provided by
  `isUnitNormSurjective_integralCentralizer`, with its inverse, gives an element of `GL_n(F)`
  with entries of it and of its inverse in `O`, commuting with `γ`, and with `u = σ(w) w`.
- `isTwistedCosetCondition_unitaryIntegral_of_isUnit_sub` (main theorem): under the same
  hypotheses, `IsTwistedCosetCondition (MonoidHom.id σ.unitary) γ (unitaryIntegralSubgroup σ O)`:
  every `x ∈ U` with `x⁻¹ γ x ∈ U ∩ GL_n(O)` is `c' k` with `c' ∈ U` centralizing `γ` and
  `k ∈ U ∩ GL_n(O)`. It is `isTwistedCosetCondition_unitaryIntegral` with `hσ` supplied by
  `units_mem_integralSubgroup_of_map_mem` and `hnorm` by
  `exists_norm_of_mem_twistedCentralizer`.

## The hypotheses on `c` and `τ`

Let `F` be a nonarchimedean local field with valuation ring `O`, quadratic and unramified over a
subfield `F₀` with Galois automorphism `c`, and let `σ` be the adjoint involution
`x ↦ J⁻¹ c(x)ᵀ J` of a hermitian form with matrix `J ∈ GL_n(O)`. Then `σ` preserves `M_n(O)`,
`σ(a · 1) = c(a) · 1`, and `c` restricts to a ring automorphism of `O`. The residue field
extension is quadratic and `c` induces its nontrivial automorphism, so an element `τ ∈ O` whose
residue class is not fixed has `τ - c(τ)` of nonzero residue class, a unit. The hypothesis
`hτ` is where unramifiedness enters: if `F/F₀` is ramified, `c` acts trivially on the residue
field and `τ - c(τ)` lies in the maximal ideal for every `τ ∈ O`. In the example of
[the integral coset condition on a unitary group](UnitaryIntegralCoset.md) where `hnorm` fails
(`O = ℤ₃` in `F = ℚ₃(i)`, `σ` the conjugate transpose), `σ` acts trivially on the scalars of
`ℤ₃`, so `c` is the identity and `τ - c(τ) = 0`.

The Lean proof does not decompose the centralizer into fields as in the argument on that page,
and does not identify `M_n(O) ∩ Z(γ)` with `O[γ]`: it uses only that the integral centralizer
is a commutative ring, finite over `O`, with an involution preserving `𝔪 B`. Separability of
the characteristic polynomial enters only through the commutativity of the centralizer and
through `isTwistedCosetCondition_unitaryIntegral`.

## Origin

That integral units of an unramified extension of local fields are norms of integral units is
Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its Corollary and Remark 1, printed
p. 82 (`serre-1979-local-fields`). Its use for the integral coset condition of unit elements at
good places is standard in comparisons of trace formulas; the form proved here, for integral
centralizers that need not be domains, is derived for the Library from
[`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md).
