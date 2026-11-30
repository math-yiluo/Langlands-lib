# Spherical characters of the summands of factored cyclic scalar spectra

Module `Langlands.TraceFormula.CyclicScalarSummandSphericalCharacters`, namespace
`Langlands.TraceFormula`. It states `CyclicScalarSummandSphericalCharacterStatement` and proves it
as `cyclicScalarSummandSphericalCharacter`. The section `Generic` proves the same dichotomy for an
arbitrary irreducible admissible unitarizable representation of the local scheme points; the rest
of the module repeats the instance and notation header of
`Langlands.TraceFormula.CyclicScalarFactoredSpectra` (whose instances are private there), so that
the statement is written in the same terms as the structure `CyclicScalarFactoredSpectra`.

Throughout, `p` is a finite place of `K`, `n = r + 1`, and:

- `UE p = weilSpectralIntegralSubgroup K L n p` and `μE p = weilSpectralFiniteHaar K L n p` are the
  integral subgroup and the Haar measure of mass one on it of the points at `p` of the Weil
  restriction `cyclicWeilGroup K L n` of `GL_n` from `L` to `K`; these points are identified with
  the product of the groups `GL_n(L_q)` over the places `q` of `L` above `p`
  (`FinitePlacesAbove L p`);
- `UF p = baseSpectralIntegralSubgroup K n p` and `μF p = baseSpectralFiniteHaar K n p` are the
  integral subgroup and the Haar measure of mass one on it of the points at `p` of
  `cyclicBaseGroup K n = GL_n` over `K` (module `Langlands.TraceFormula.CyclicFiniteSpectralData`);
- `1_UE` is `TestFunction.characteristic (UE p).isClopen (isCompact_localIntegralSubgroup K L n p)`
  and `1_UF` is `TestFunction.characteristic (UF p).isClopen (isCompact_glIntegralSubgroup K n p)`,
  the characteristic functions of the integral subgroups;
- for a family `h q ∈ SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q) r` of spherical
  functions on `GL_n(L_q)`, one for each place `q` above `p`, `sph h` is the test
  `weilSpectralFiniteTest K L r p (TestFunction.pullback (finiteTensorGLCoordinates K L p n).toHomeomorph
  (SchwartzBruhat.piTensor fun q => finiteTowerSphericalTest q r (h q)))`: the tensor product of
  the spherical functions, pulled back to the Weil scheme points, whose value at `x` is
  `∏ q, h q (x_q)`;
- for `x ∈ SphericalHeckeAlgebra (CompletionPadic.padicField p) r`, a spherical function on
  `GL_n(K_p)`, the test `baseSpectralFiniteTest K n p (finiteSphericalTest p r x)` is `x` pulled
  back to the base scheme points.

## Generic results

- `weilSpectralSphericalTest_one`: `weilSpectralSphericalTest K L r p (fun _ => 1) = 1_UE`. The
  spherical test of the unit family is the unit of the Hecke corner
  (`weilSpectralSphericalCorner_one`), which is the normalized indicator `(μE p (UE p))⁻¹ · 1_UE`
  (`HeckeAlgebra.normalizedIndicator_apply`), and `μE p (UE p) = 1`
  (`weilSpectralFiniteHaar_self`).
- `baseSpectralSphericalTest_one`: `baseSpectralSphericalTest K r p 1 = 1_UF`, in the same way, with
  `map_one` for the algebra map `baseSpectralSphericalCorner K r p` and
  `baseSpectralFiniteHaar_self`.
- `weilSpectralTwistedSphericalCharacter`: let `ρ` be a complex representation of the Weil scheme
  points at `p` (on a space in any universe) that is admissible (witness `hρ`), irreducible and
  unitarizable, let `α` be a group automorphism of these points with `α g ∈ UE p ↔ g ∈ UE p` for
  all `g`, and let `A : ρ.Equiv (ρ.comp α.toMonoidHom)`. Write `T f` for
  `twistedDistribution (μE p) ρ hρ A.toLinearMap f`. Then
  - if `T 1_UE ≠ 0`, there are homomorphisms of complex algebras
    `χ q : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q) r →ₐ[ℂ] ℂ`, one for each
    place `q` of `L` above `p`, such that `T (sph h) = T 1_UE * ∏ q, χ q (h q)` for every family
    `h`, `‖χ q h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (FiniteExtension.towerPadicField p q) r)(g)` and
    `χ q (star h)` is the complex conjugate of `χ q h`, for every `q` and `h`;
  - if `T 1_UE = 0`, then `T (sph h) = 0` for every family `h`.
- `baseSpectralUnitSphericalCharacter`: let `ρ` be a complex representation of the base scheme
  points at `p` that is admissible (witness `hρ`), irreducible and unitarizable, and write `D f`
  for `Character.distribution (μF p) ρ hρ f`. Then
  - if `D 1_UF ≠ 0`, there is a homomorphism of complex algebras
    `χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ` with
    `D (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = D 1_UF * χ x`,
    `‖χ x‖ ≤ ∫ ‖x g‖ d(sphericalHaar (CompletionPadic.padicField p) r)(g)` and `χ (star x)` the
    complex conjugate of `χ x`, for every `x`;
  - if `D 1_UF = 0`, then `D (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = 0` for
    every `x`.

The module's section `Generic` restates, as private local instances, the Borel σ-algebras on the
matrix groups, local compactness, the Hausdorff property and total disconnectedness of the groups
`GL_n(w)` over the completions and of the scheme points at `p` (through
`weilSpectralProductCoordinates K L r p` and `localMatrixHomeomorph K n p`), and the Haar property
of `μE p` and `μF p`.

## Context of the main statement

The parameters are those of `CyclicScalarFactoredSpectra`: number fields `K L : Type u` with `L`
finite over `K`, a natural number `r`, `σ : L ≃ₐ[K] L`, families of measures `mF a` on `GL_n(K_a)`
for the infinite places `a` of `K` and `mL b` on `GL_n(L_b)` for the infinite places `b` of `L`
(arbitrary measures: no Haar hypothesis is made on them), fixed scalar cuspidal spectra
`D : CyclicScalarCuspidalSpectra K L r σ` and a supplied structure of factored spectra
`C : CyclicScalarFactoredSpectra K L r σ mF mL D`. The statement does not construct `C`: the
Library's proposition `CyclicScalarFactoredSpectraStatement`, which produces such a structure, is
where the measures `mF a` and `mL b` are assumed to be Haar measures, and the statement here holds
for every `C` whatever the measures are. No compactness hypothesis is made.

- For an ordinary summand `Q : D.ordinary`, `C.lower Q` are restricted trace factors of `Q`
  (`RestrictedCuspidalTraceFactors`, module `Langlands.TraceFormula.RestrictedCuspidalTraceFactors`)
  for the subgroups `UF` and the measures `μF`: at every finite place `p` an irreducible admissible
  representation `(C.lower Q).ρ p` of the base scheme points at `p`, with admissibility witness
  `(C.lower Q).admissible p`.
- For a fixed upper summand `Q` (a twisted summand `Q : D.twisted` with `D.perm Q = Q`),
  `C.upper Q` are restricted trace factors of `Q` for `UE` and `μE`, with representations
  `(C.upper Q).ρ p` of the Weil scheme points at `p`, and `C.twist Q` are twist factors on them
  (`RestrictedCuspidalTwistFactors`): at every finite `p` an intertwiner
  `(C.twist Q).A p` from `(C.upper Q).ρ p` to its composite with the automorphism
  `AdelicGroupAutomorphism.placeAut K (AdelicGroupAutomorphism.unitGaloisAut K L (cyclicBaseGroup K n) σ) (.inr p)`
  of the Weil scheme points induced by `σ`.

## Statement

`CyclicScalarSummandSphericalCharacterStatement K L r σ mF mL D C` is the conjunction of:

1. for every fixed upper summand `Q` and every finite place `p`, writing `T f` for
   `twistedDistribution (μE p) ((C.upper Q).ρ p) ((C.upper Q).admissible p) ((C.twist Q).A p).toLinearMap f`:
   - if `T 1_UE ≠ 0`, there are homomorphisms of complex algebras
     `χ q : SphericalHeckeAlgebra (FiniteExtension.towerPadicField p q) r →ₐ[ℂ] ℂ` for the places
     `q` of `L` above `p` with `T (sph h) = T 1_UE * ∏ q, χ q (h q)` for every family `h`,
     `‖χ q h‖ ≤ ∫ ‖h g‖ d(sphericalHaar (FiniteExtension.towerPadicField p q) r)(g)` and
     `χ q (star h) = conj (χ q h)` for every `q` and `h`;
   - if `T 1_UE = 0`, then `T (sph h) = 0` for every family `h`;
2. for every ordinary summand `Q` and every finite place `p`, writing `D f` for
   `Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) f`:
   - if `D 1_UF ≠ 0`, there is a homomorphism of complex algebras
     `χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ` with
     `D (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = D 1_UF * χ x`,
     `‖χ x‖ ≤ ∫ ‖x g‖ d(sphericalHaar (CompletionPadic.padicField p) r)(g)` and
     `χ (star x) = conj (χ x)` for every `x`;
   - if `D 1_UF = 0`, then `D (baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = 0`
     for every `x`.

Every finite place is covered, including those where the factors are not unramified: there the
trace on the characteristic function of the integral subgroup may vanish, and the second
alternative applies.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, printed p. 55 (PDF p. 69), before (6.2): the representations occurring
in the twisted and ordinary trace formulae are separated "by using their components at infinity
and their Hecke eigenvalues". The statement records, for the local factors of the summands of both trace formulae, the action of the
spherical Hecke algebras through characters which this separation uses. It is derived from the
spherical characters of irreducible admissible unitarizable representations of the scheme points (`weilSpectralSphericalCharacter`, `baseSpectralSphericalCharacter`) and from the
vanishing of the traces of bi-invariant tests on representations without fixed vectors.

## Proof

The generic results. By `weilSpectralSphericalTest_eq_weilSpectralFiniteTest`, `sph h` is
`weilSpectralSphericalTest K L r p h`, and by `weilSpectralSphericalTest_one`, `1_UE` is the
spherical test of the unit family. If `ρ` has no nonzero vector fixed by `UE p`,
`twistedDistribution_weilSpectralSphericalTest_eq_zero` makes every `T (sph h)` and `T 1_UE` zero,
so the first alternative has a false hypothesis and the second holds. Otherwise
`weilSpectralSphericalCharacter` (module `Langlands.TraceFormula.WeilSpectralSphericalCharacter`)
gives characters `χ q` with the bound and the star property, and, for the given `α` and `A`, that
the twisted trace of the unit test is nonzero and that the twisted trace of the spherical test of
`h` is the unit value times `∏ q, χ q (h q)`; this is the first alternative, and the second has a
false hypothesis. On the base side, `baseSpectralSphericalTest_eq_baseSpectralFiniteTest` and
`baseSpectralSphericalTest_one` identify the tests in the same way; without fixed vectors
`distribution_baseSpectralSphericalTest_eq_zero` gives vanishing. With fixed vectors
`baseSpectralSphericalCharacter` (module `Langlands.TraceFormula.BaseSpectralSphericalCharacter`)
gives `χ` with `D (baseSpectralSphericalTest K r p x) = χ x`, the bound and the star property;
at `x = 1` this gives `D 1_UF = χ 1 = 1`, so the identity reads `D (…) = D 1_UF * χ x` and the
second alternative has a false hypothesis.

The main statement. For a fixed upper summand `Q` and a place `p`, apply
`weilSpectralTwistedSphericalCharacter` to `(C.upper Q).ρ p`, its admissibility and
irreducibility fields, its unitarizability `RestrictedCuspidalTraceFactors.isUnitarizable`
(module `Langlands.TraceFormula.BaseSpectralSphericalCharacter`: the inner product of the cuspidal
`L²` space pulled back along a local occurrence), the automorphism `α` underlying
`AdelicGroupAutomorphism.placeAut K (AdelicGroupAutomorphism.unitGaloisAut K L (cyclicBaseGroup K n) σ) (.inr p)`,
which preserves `UE p` by `unitGalois_placeAut_mem_weilSpectralIntegralSubgroup`, and
`A = (C.twist Q).A p`. For an ordinary summand `Q`, apply `baseSpectralUnitSphericalCharacter` to
`(C.lower Q).ρ p` with the same fields.
