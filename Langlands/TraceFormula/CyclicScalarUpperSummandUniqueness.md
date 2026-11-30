# Spherical characters separate the fixed Weil summands

Let `L/K` be a finite extension of number fields with compact adele quotient of `L`, `r : ℕ`
and `σ ∈ Gal(L/K)`. With the notation of `Langlands/TraceFormula/CyclicScalarUpperSatakeLabel.md`,
`W = cyclicWeilGroup K L (r + 1)` is the Weil restriction of `GL_(r+1)`, `SE` its full cuspidal
`L²` space for the positive scalar quotient, `D : CyclicScalarCuspidalSpectra K L r σ` a
decomposition into irreducible closed summands with the twist permutation, and
`C : CyclicScalarFactoredSpectra K L r σ mF mL D` the local factors `(C.upper Q).ρ v` of the
twist-fixed summands `Q : {Q : D.twisted // D.perm Q = Q}` at the finite places `v` of `K`.

This module proves that the spherical characters of the local factors at almost all places
determine a twist-fixed summand, assuming the recovery of cuspidal classes over `L` from their
Euler polynomials. This is the form of strong multiplicity one used to isolate one upper
summand in the trace comparison: each summand comes from a cuspidal representation of
`GL_(r+1)(𝔸_L)`, its local factors at almost all places determine the Satake parameters of
that representation, these determine its class, and the class determines the summand by
multiplicity one.

## General facts

- `prod_algHom_injective`: for a finite type `Q` and complex algebras `H q`, two families
  `χ₁ χ₂ : ∀ q, H q →ₐ[ℂ] ℂ` with `∏ q, χ₁ q (x q) = ∏ q, χ₂ q (x q)` for every family `x` are
  equal (evaluate at the family equal to `y` at `q` and to `1` elsewhere).
- `eventually_forall_above_notMem`: for a finite set `T` of finite places of `L`, at all but
  finitely many finite places `v` of `K` every place of `L` above `v` lies outside `T`; the
  exceptions lie among the places of `K` below the elements of `T`
  (`IsDedekindDomain.HeightOneSpectrum.under`, with `Ideal.LiesOver.over`).
- `cuspidalOperatorRealization_eq_of_realization_eq`: two cuspidal operator realizations with
  the same underlying operator realization are equal (the other fields are propositions).

## A realization in each summand

`CyclicScalarUpperSummandRealizationStatement K L r σ D Q` says that there are a cuspidal
realization `R` of `GL_(r+1)` over `L` and a linear map `Ψ : R.Space →ₗ[ℂ] SE` such that each
`Ψ f` is the class of the function induced by `f` on the positive rational quotient of `W`
(`IsWeilFormClass K L r Z zE (Ψ f) (R.realization.toContinuous f)`) and the closure of the image
of `Ψ` is `Q`. `cyclicScalarUpperSummandRealization` proves it from
`weilGeneralLinearCuspidalSummandRealization`
(`Langlands/TraceFormula/WeilGeneralLinearCuspidalSummandRealizationProof.lean`), since a member
of `D.twisted` is a nonzero closed irreducible invariant subspace (`D.twisted_irreducible`). The
proof is elaborated with `AffineWeil.groupScheme` locally irreducible, which keeps the
unification of the Weil group scheme short; the statement is a separate definition elaborated
without that attribute.

## Equal Euler polynomials

`cyclicScalarUpper_sameEulerPolynomials`: let `Q₁`, `Q₂` be twist-fixed summands, `R₁`, `R₂`
cuspidal realizations of `GL_(r+1)` over `L` with spectral presentations `P₁`, `P₂` (in arbitrary
factor universes), and `Ψ₁`, `Ψ₂` linear maps into `SE` sending each vector to its class
(`IsWeilFormClass`) with image in `Q₁`, respectively `Q₂`. Suppose that at all but finitely many
finite places `v` of `K`, for every family `h q ∈ SphericalHeckeAlgebra (towerPadicField v q) r`
over the places `q` of `L` above `v`,

`Character.distribution (weilSpectralFiniteHaar K L (r + 1) v) ((C.upper Q₁).ρ v) _ (weilSpectralSphericalTest K L r v h)`
equals the same expression for `Q₂`.

Then `P₁.spectralSystem.SameEulerPolynomials P₂.spectralSystem`.

Proof. At all but finitely many `v`, the hypothesis holds, every place above `v` is outside the
exceptional sets of `P₁` and `P₂` (`eventually_forall_above_notMem`), and `v` is outside the
exceptional sets of the two families of local factors, where the vectors fixed by
`weilSpectralIntegralSubgroup K L (r + 1) v` form a line (`unitFixedLine`), hence a nonzero
space. There `weilSpectralSphericalCharacter` (`Langlands/TraceFormula/WeilSpectralSphericalCharacter.lean`),
applied with irreducibility and unitarizability of the factors
(`RestrictedCuspidalTraceFactors.isUnitarizable`, `Langlands/TraceFormula/BaseSpectralSphericalCharacter.lean`),
gives characters `χ₁`, `χ₂` whose products compute the two characters on spherical tests;
`cyclicScalarUpperSatakeLabel` makes each `χᵢ q` the Satake character at the eigenvalues of `Pᵢ`
at `q`. The hypothesis and `prod_algHom_injective` give `χ₁ = χ₂`, and a Satake character
determines its parameter (`eq_of_standardHeckeScalar_eq`,
`Langlands/Representation/Unramified/TwistedHeckeScalars.lean`), so the eigenvalues, hence the
Euler polynomials, of `P₁` and `P₂` agree at every place above `v`. The places of `L` above all
but finitely many places of `K` are all but finitely many places of `L`
(`eventually_cofinite_of_forall_above`,
`Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceComparisons.lean`).

## Uniqueness

`CyclicScalarUpperSummandUniquenessStatement K L r σ mF mL D C` says: assume
`CuspidalEulerConstituentRecoveryAt.{u, u} L`
(`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityReduction.lean`), the recovery of
finite families of cuspidal classes over `L` from the Euler polynomials of their spectral systems
attached through presentations with factors in the universe of `L`. If two twist-fixed summands
`Q₁`, `Q₂` have, at all but finitely many finite places `v` of `K`, local factors
`(C.upper Q₁).ρ v` and `(C.upper Q₂).ρ v` with the same character
(for `weilSpectralFiniteHaar K L (r + 1) v`) on every spherical test
`weilSpectralSphericalTest K L r v h`, then `Q₁ = Q₂`.

`cyclicScalarUpperSummandUniqueness` proves it. `cyclicScalarUpperSummandRealization` gives
realizations `R₁`, `R₂` with maps `Ψ₁`, `Ψ₂` whose images have closures `Q₁`, `Q₂`. Each `Rᵢ`
contains an irreducible admissible finite slice (`cuspidalIrreducibleAdmissibleFiniteSliceExistence`,
`Langlands/Automorphic/CuspidalAdmissible/Existence.lean`) and therefore has a spectral
presentation `Pᵢ` with factors in the universe of `L`
(`CuspidalOperatorRealization.exists_presentation_of_finiteSlice`,
`Langlands/Automorphic/CuspidalSlicePresentation.lean`). By
`cyclicScalarUpper_sameEulerPolynomials` the systems of `P₁` and `P₂` have the same Euler
polynomials, so the recovery premise, through `HeckeIsolation.eq_of_sameEulerPolynomials`
(`Langlands/TraceFormula/CuspidalHeckeFamilyIsolation.lean`), gives equal classes of `R₁` and `R₂`.
Equivalent cuspidal realizations have the same realization (`cuspidalOperatorMultiplicityOne`,
`Langlands/Automorphic/CuspidalOperatorMultiplicityOneProof.lean`), so `R₁ = R₂`. Two classes
induced by the same function are equal, so `Ψ₁ = Ψ₂`, and `Q₁` and `Q₂` are the closure of the
same image.
