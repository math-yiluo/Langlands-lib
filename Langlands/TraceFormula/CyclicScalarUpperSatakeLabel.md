# Satake labels of the spherical characters of fixed Weil summands

Let `L/K` be a finite extension of number fields, `r : ℕ` and `σ ∈ Gal(L/K)`. The cyclic trace
comparison decomposes the cuspidal `L²` spectrum of the Weil restriction
`W = cyclicWeilGroup K L (r + 1)` of `GL_(r+1)` into irreducible closed summands
(`CyclicScalarCuspidalSpectra K L r σ`, `Langlands/TraceFormula/CyclicScalarCuspidalSpectralComparison.lean`),
and attaches to each summand `Q` fixed by the twist permutation local factors
`(C.upper Q).ρ v` at the finite places `v` of `K`, irreducible admissible representations of
the scheme points `PlaceGroupPoints K W (.inr v)` (`C : CyclicScalarFactoredSpectra`,
`Langlands/TraceFormula/CyclicScalarFactoredSpectra.lean`). These scheme points are identified
with `∏ q, GL_(r+1)(L_q)` over the places `q` of `L` above `v` by
`weilSpectralProductCoordinates K L r v`, and `WeilSpectralSphericalCharacterStatement`
(`Langlands/TraceFormula/WeilSpectralSphericalCharacter.lean`) gives, at a place where the
factor has a nonzero vector fixed by the integral subgroup, characters `χ q` of the spherical
Hecke algebras `SphericalHeckeAlgebra (towerPadicField v q) r` of the completions `L_q` whose
product computes the character of the factor on the spherical tests
`weilSpectralSphericalTest K L r v h`.

This module identifies those characters: when the summand contains the `L²` classes of the
vectors of a cuspidal realization `R` of `GL_(r+1)` over `L` with a spectral presentation `P`,
the `χ q` are the Satake characters at the eigenvalues of `P` at the places `q`, at every
place `v` of `K` all of whose places above are outside the exceptional set of `P`. This is the
classical fact that the local component at `v` of the summand is the tensor product of the
unramified local components of the cuspidal representation of `GL_(r+1)(𝔸_L)` at the places
above `v`, on whose spherical lines the spherical Hecke algebras act through the Satake
characters of their parameters.

Throughout, `Q` (in the first two results) denotes the finite type
`FinitePlacesAbove L p` of places of `L` above a finite place `p` of `K`, the groups carry
their Borel σ-algebras, `μE = weilSpectralFiniteHaar K L (r + 1) p` is the Haar measure of the
scheme points at `p`, and `μQ q = finiteIntegralHaar L (r + 1) q` is the Haar measure of
`GL_(r+1)(L_q)` giving `GL_(r+1)(𝒪_q)` mass one (`Langlands/TraceFormula/CyclicTraceLocalHaar.lean`).

## Characters of external tensor products on spherical tests

Let `π q`, for `q : Q`, be admissible complex representations of
`FiniteLocalGL L (r + 1) q = GL_(r+1)(L_q)`, and `ρ` an admissible representation of
`PlaceGroupPoints K W (.inr p)` with an equivalence `E` from
`(FiniteTensor.external π).comp (weilSpectralProductCoordinates K L r p).toMonoidHom`, the
external tensor product read through the coordinates, to `ρ`.

- `distribution_weilSpectralSphericalTest_of_external`: for every family
  `h q ∈ SphericalHeckeAlgebra (towerPadicField p q) r`,
  `Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h)` equals
  `∏ q, Character.distribution (μQ q) (π q) (hπ q) (finiteTowerSphericalTest q r (h q))`.

  Proof. The measure `μE` is the pushforward of `Measure.pi μQ` along the inverse of the
  coordinates (`weilSpectralFiniteHaar_measurePreserving`), and the spherical test is the
  pullback along the coordinates of the tensor product `SchwartzBruhat.piTensor` of the tests
  `finiteTowerSphericalTest q r (h q)` (both have value `∏ q, h q (x_q)`, by
  `weilSpectralSphericalTest_apply`). So `localFactor_distribution_eq`
  (`Langlands/TraceFormula/LocalFactorTraceCoordinates.lean`) turns the left side into the
  character of the external tensor product at the tensor product test for `Measure.pi μQ`, and
  `twistedDistribution_external_piTensor` (`Langlands/BaseChange/ExternalTensorTwistedCharacter.lean`)
  with the identity endomorphisms (`PiTensorProduct.map_id`, `twistedDistribution_one`)
  computes it as the product.

- `eq_of_external_hasSphericalScalar`: suppose moreover that for each `q` and each
  `h ∈ SphericalHeckeAlgebra (towerPadicField p q) r` the function `h` acts on `π q` as the
  scalar `χ' q h` times the characteristic function of `FiniteAdelicGL.localIntegral L (r + 1) q`
  (`HasSphericalScalar`, `Langlands/TraceFormula/CuspidalLocalSphericalCharacter.lean`), and that
  `χ` is a family of algebra characters with
  `Character.distribution μE ρ hρ (weilSpectralSphericalTest K L r p h) = ∏ q, χ q (h q)` for
  every family `h`. Then `χ = χ'`.

  Proof. Let `c q` be the character of `π q` at the characteristic function of the integral
  subgroup. The twisted part of `HasSphericalScalar`, for the identity endomorphism and the
  mass-one measure `μQ q` (`finiteIntegralHaar_self`), gives
  `Character.distribution (μQ q) (π q) _ (finiteTowerSphericalTest q r h) = χ' q h * c q`. With the
  first result, `∏ q, χ q (h q) = (∏ q, χ' q (h q)) * ∏ q, c q` for every family `h`. For the unit
  family all characters take the value one, so `∏ q, c q = 1`, and therefore
  `∏ q, χ q (h q) = ∏ q, χ' q (h q)` for every family. Evaluating at the family equal to `x` at
  `q` and to `1` elsewhere (`Function.update`) gives `χ q x = χ' q x`.

## The labels of a fixed summand

Fix `C : CyclicScalarFactoredSpectra K L r σ mF mL D`, a twist-fixed summand
`Q : {Q : D.twisted // D.perm Q = Q}`, a cuspidal realization `R` of `GL_(r+1)` over `L` (with
compact adele quotient of `L`), a spectral presentation `P : CuspidalSpectralPresentation.{u, uV} R`
in an arbitrary factor universe, and a finite place `v` of `K`. Write `SE` for the full cuspidal
`L²` space of `W` with its positive scalar quotient (`fullAEL2CuspidalSubmodule`), as in
`Langlands/TraceFormula/CyclicScalarFactoredSpectra.lean`.

`CyclicScalarUpperSatakeLabelStatement K L r σ mF mL D C Q R P v` says: for every linear map
`Φ : R.Space →ₗ[ℂ] SE` such that

1. each `Φ f` is the class of the function induced by `f` on the positive rational quotient of
   `W` (`IsWeilFormClass K L r Z zE (Φ f) (R.realization.toContinuous f)`, with `Z` the
   multiplicative group and `zE = weilGeneralLinearScalarMap K L r` its scalar embedding), and
2. the image of `Φ` lies in `Q`,

for every proof `hv` that every place `q` of `L` above `v` lies outside
`P.spectralSystem.exceptional`, and for every family `χ` of algebra characters
`SphericalHeckeAlgebra (towerPadicField v q) r →ₐ[ℂ] ℂ` such that

3. `Character.distribution (weilSpectralFiniteHaar K L (r + 1) v) ((C.upper Q).ρ v) _ (weilSpectralSphericalTest K L r v h) = ∏ q, χ q (h q)`
   for every family `h`,

each `χ q` is the Satake character at the eigenvalues of `P` at `q`:
`IsSatakeCharacter (towerPadicField v q) r (P.spectralSystem.eigenvalues q (hv q)) (χ q)`
(`Langlands/BaseChange/UnramifiedHecke.lean`).

`cyclicScalarUpperSatakeLabel` proves it. Outside the exceptional set the components
`P.localComponent q` are irreducible and admissible (`P.unramified` with
`localComponent_isIrreducible_iff`, `localComponent_isAdmissible_iff`). The image of `Φ` lies in
the closed summand `Q`, so local uniqueness of the factor (`(C.upper Q).localUniqueness`) holds for
irreducible smooth occurrences in the closure of the image of `Φ`, and
`weilCuspidalGroupedFactorEquiv` (`Langlands/TraceFormula/WeilCuspidalGroupedFactorIdentification.lean`)
gives an equivalence from the external tensor product of the components `P.localComponent q`,
read through `finiteWeilPointCoordinates K L r v` (the same coordinates as
`weilSpectralProductCoordinates K L r v`), to `(C.upper Q).ρ v`. At each `q`,
`cuspidalTowerSphericalCharacter` (`Langlands/TraceFormula/CuspidalLocalSphericalCharacter.lean`)
gives a Satake character `χ' q` at the eigenvalues of `P` at `q` through which every spherical
function acts on `P.localComponent q` as a spherical scalar. Then
`eq_of_external_hasSphericalScalar` gives `χ = χ'`.

The proof is elaborated with `AffineWeil.groupScheme` locally irreducible, which keeps the
unification of the Weil group scheme in the identification above short; the statement is a
separate definition elaborated without that attribute.

`cyclicScalarUpperExternalEquiv` gives the local factor equivalence at any finite
place where the presented factors are irreducible and admissible. It applies the
occurrence and uniqueness argument described above, prior to the use of spherical
characters.
