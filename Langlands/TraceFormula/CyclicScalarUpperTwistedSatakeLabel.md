# Satake labels and uniqueness for twisted spherical characters of fixed Weil summands

With the notation of `Langlands/TraceFormula/CyclicScalarUpperSatakeLabel.md` and
`Langlands/TraceFormula/CyclicScalarUpperSummandUniqueness.md`: `L/K` is a finite extension of
number fields, `σ ∈ Gal(L/K)`, `C : CyclicScalarFactoredSpectra K L r σ mF mL D` gives the local
factors `(C.upper Q).ρ p` of the twist-fixed summands `Q` of the cuspidal spectrum of the Weil
restriction `W` of `GL_(r+1)` at the finite places `p` of `K`, and `(C.twist Q).A p` is the
intertwiner of `(C.upper Q).ρ p` with its twist by the automorphism
`placeAut K (unitGaloisAut K L (cyclicBaseGroup K (r + 1)) σ) (.inr p)` of the scheme points at
`p`. The measure is `weilSpectralFiniteHaar K L (r + 1) p`, and `1_p` below is the characteristic
function of the integral subgroup `weilSpectralIntegralSubgroup K L (r + 1) p`.

The twisted trace comparison computes the local factors through twisted traces against
`(C.twist Q).A p`. This module shows that the characters of the spherical Hecke algebras read off
from these twisted traces are the ordinary spherical characters of the factor, so the Satake labels
and the uniqueness of the two modules above apply to them. This is the classical fact that off the
exceptional sets the line of fixed vectors is preserved by the intertwiner, which acts on it by a
nonzero scalar, while the Hecke algebra acts on it by one character.

## Twisted spherical characters

`IsUpperTwistedSphericalCharacter K L r σ mF mL D C Q p χ`, for a family `χ q` of algebra
characters of `SphericalHeckeAlgebra (towerPadicField p q) r` over the places `q` of `L` above `p`,
says that the twisted trace `twistedDistribution _ ((C.upper Q).ρ p) _ ((C.twist Q).A p) 1_p` is
nonzero and that for every family `h` the twisted trace at
`weilSpectralFiniteTest K L r p (pullback along finiteTensorGLCoordinates of the tensor product of the finiteTowerSphericalTest q r (h q))`
equals that twisted trace times `∏ q, χ q (h q)`.

## Twisted characters are ordinary characters

`CyclicScalarUpperTwistedCharacterOrdinaryStatement K L r σ mF mL D C`: for every fixed summand
`Q`, place `p` and twisted spherical character `χ` of `Q` at `p`, the ordinary character of
`(C.upper Q).ρ p` at `weilSpectralSphericalTest K L r p h` is `∏ q, χ q (h q)` for every family `h`.

`cyclicScalarUpperTwistedCharacterOrdinary` proves it. The spherical test of the unit family is
`1_p` (private lemma, from `weilSpectralSphericalCorner_one`, `HeckeAlgebra.normalizedIndicator_apply`
and `weilSpectralFiniteHaar_self`). If the factor had no nonzero vector fixed by the integral
subgroup, its twisted traces on spherical tests would vanish
(`twistedDistribution_weilSpectralSphericalTest_eq_zero`), against the nonzero twisted trace of
`1_p`. So `weilSpectralSphericalCharacter` (`Langlands/TraceFormula/WeilSpectralSphericalCharacter.lean`),
with irreducibility and unitarizability of the factor and the stability of the integral subgroup
under the Galois twist (`unitGalois_placeAut_mem_weilSpectralIntegralSubgroup`), gives a family
`χ₀` with the ordinary product formula and the twisted product formula for `(C.twist Q).A p`. The
spherical test of `h` is the pulled-back test above
(`weilSpectralSphericalTest_eq_weilSpectralFiniteTest`), so the twisted product formulas of `χ`
and `χ₀` have the same nonzero unit term, hence `∏ q, χ q (h q) = ∏ q, χ₀ q (h q)` for every `h`, and
`χ = χ₀` by `prod_algHom_injective`.

## Satake labels

`CyclicScalarUpperTwistedSatakeLabelStatement K L r σ mF mL D C Q R P`: for a cuspidal realization
`R` over `L` with a presentation `P` and every map `Φ` sending the vectors of `R` to their Weil form
classes (`IsWeilFormClass`) with image in `Q`, at all but finitely many finite places `p` of `K`
every place `q` above `p` is outside the exceptional set of `P` (proof `hv`), and every twisted
spherical character `χ` of `Q` at `p` satisfies
`IsSatakeCharacter (towerPadicField p q) r (P.spectralSystem.eigenvalues q (hv q)) (χ q)` for all
`q`. `cyclicScalarUpperTwistedSatakeLabel` combines `eventually_forall_above_notMem`, the previous
result and `cyclicScalarUpperSatakeLabel`.

## Uniqueness

`CyclicScalarUpperTwistedSummandUniquenessStatement K L r σ mF mL D C`: assume
`CuspidalEulerConstituentRecoveryAt.{u, u} L`. Let `s` be a finite set of finite places of `K`, and
`χ₁`, `χ₂` families indexed by the places `p ∉ s` and the places `q` above them, with `χ₁ p` a
twisted spherical character of `Q₁` at `p` and `χ₂ p` one of `Q₂` at `p` for every `p ∉ s`. If
`χ₁ p q = χ₂ p q` for all `p` and `q`, then `Q₁ = Q₂`. `cyclicScalarUpperTwistedSummandUniqueness`
proves it: by the ordinary-character result the ordinary characters of the two factors agree on
spherical tests at every `p ∉ s`, and `cyclicScalarUpperSummandUniqueness` applies.
