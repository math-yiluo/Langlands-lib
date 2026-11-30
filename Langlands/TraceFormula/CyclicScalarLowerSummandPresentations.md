# Presentations of the ordinary summands of a cyclic scalar spectrum in an arbitrary universe

Module `Langlands.TraceFormula.CyclicScalarLowerSummandPresentations`, namespace
`Langlands.TraceFormula`. It states `CyclicScalarLowerSummandPresentationsStatement.{u, uV}` and
proves it as `cyclicScalarLowerSummandPresentations`, at all universe levels `u` (of the number
fields) and `uV` (of the local factors of the presentations). The module repeats the instance and
notation header of `Langlands.TraceFormula.CyclicScalarLowerSummandPackage` (whose instances are
private there), so that its statement is written in the same terms as
`CyclicScalarLowerSummandPackageStatement`.

## Context

The parameters are those of `CyclicScalarLowerSummandPackage`: number fields `K L : Type u` with
`L` finite over `K`, a natural number `r` (`n = r + 1`), `σ : L ≃ₐ[K] L`, families of measures
`mF a` on `GL_n(K_a)` for the infinite places `a` of `K` and `mL b` on `GL_n(L_b)` for the
infinite places `b` of `L` (arbitrary measures: no Haar hypothesis is made on them), fixed scalar
cuspidal spectra `D : CyclicScalarCuspidalSpectra K L r σ` and a supplied structure of factored
spectra `C : CyclicScalarFactoredSpectra K L r σ mF mL D`; moreover the adele quotient of `K` is
compact (`[CompactSpace (AdeleQuotient K)]`). The statement does not construct `C` and holds for
every `C` whatever the measures are.

- `D.ordinary` is a set of closed irreducible invariant subspaces of the full almost-everywhere
  cuspidal subspace of `L²` of the quotient of `GL_n(𝔸_K)` by the positive real scalars and the
  rational points.
- For `Q : D.ordinary`, `C.lower Q` are restricted trace factors of the summand `Q`: at every
  finite place `v` an admissible representation `(C.lower Q).ρ v` of the points of `GL_n` at `v`.
- `μF v = baseSpectralFiniteHaar K n v` is the Haar measure on these points transported from
  `finiteIntegralHaar K n v`, the Haar measure on `GL_n(K_v)` giving `GL_n(𝒪_v)` mass one, and
  `baseSpectralFiniteTest K n v f` is a test `f` on `GL_n(K_v)` pulled back to these points.
- At a finite place `p`, with `F_p = CompletionPadic.padicField p`, `finiteSphericalTest p r x` is
  the test function on `GL_n(K_p)` of an element `x` of the spherical Hecke algebra
  `SphericalHeckeAlgebra F_p r`, and `1_p` denotes the characteristic function of the integral
  subgroup of the points of `GL_n` at `p`
  (`TestFunction.characteristic (baseSpectralIntegralSubgroup K n p).isClopen
  (isCompact_glIntegralSubgroup K n p)`).
- `Tr_p(t)` abbreviates the ordinary trace
  `Character.distribution (μF p) ((C.lower Q).ρ p) ((C.lower Q).admissible p) t`.

## Statement

There are, for every `Q : D.ordinary`, a cuspidal operator realization
`S Q : CuspidalOperatorRealization K r` and a spectral presentation
`P Q : CuspidalSpectralPresentation.{u, uV} (S Q)` (local factors in universe `uV`) such that:

1. `Q ↦ (S Q).isoClass` is injective: different summands have inequivalent realizations;
2. every `S Q` has a unitary central character (`HasUnitaryCentralCharacter`);
3. for every finite place `v`, the local component `(P Q).localComponent v` is irreducible and
   admissible;
4. for every finite place `v`, every admissibility proof `hπ` of the local component
   `π = ((P Q).localComponent v).representation` and every Schwartz–Bruhat function `f` on
   `GL_n(K_v)`,
   `Character.distribution (μF v) ((C.lower Q).ρ v) _ (baseSpectralFiniteTest K n v f) =
   Character.distribution (finiteIntegralHaar K n v) π hπ f`;
5. for every finite place `p` outside the exceptional set of `P Q`
   (`hp : p ∉ (P Q).spectralSystem.exceptional`) and every homomorphism
   `χ : SphericalHeckeAlgebra F_p r →ₐ[ℂ] ℂ`: if `Tr_p(1_p) ≠ 0` and
   `Tr_p(baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = Tr_p(1_p) * χ x` for every
   `x`, then `IsSatakeCharacter F_p r ((P Q).spectralSystem.eigenvalues p hp) χ`.

The statement holds for every ordinary summand; no summand is excluded. Clause 5 keeps the
hypothesis `Tr_p(1_p) ≠ 0`; the statement does not assert that it holds.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, printed p. 55 (PDF p. 69), before (6.2): the representations of the
ordinary trace formula are separated "by using their components at infinity and their Hecke
eigenvalues", the right-hand side of (6.2) being a sum of traces of cuspidal representations of
`G(𝔸)`. The statement collects, for each cuspidal summand of the ordinary side, the data this
separation uses, as `CyclicScalarLowerSummandPackageStatement` does, with presentations whose
local factors are in a universe chosen independently of the number fields. For the spherical
characters, Arthur–Clozel (1989), Chapter 1, §4.2, printed p. 37 (PDF p. 51), identifies the
spherical Hecke algebra with the symmetric Laurent polynomials on the complex diagonal torus (the
Satake isomorphism), so that its characters are the evaluations at unordered parameters; clause 5
says that a character read off from the ordinary traces is this evaluation at the eigenvalues of
the presentation, recorded as `IsSatakeCharacter`. The statement is a derived form of these
inputs.

## Proof

1–3. `cyclicScalarLowerSummandPackage` (module
`Langlands.TraceFormula.CyclicScalarLowerSummandPackage`) gives, for every `Q`, the realization
`S Q`, a presentation `P₀ Q` with local factors in universe `u` and irreducible admissible local
components, a linear map `Φ Q` from the space of `S Q` to the cuspidal space with the form classes
of its vectors and the closure of its range equal to `Q`, the unitary central characters and the
injectivity of `Q ↦ (S Q).isoClass`. `CuspidalSpectralPresentation.exists_small` (module
`Langlands.Automorphic.CuspidalPresentationUniverse`) transports `P₀ Q` to a presentation `P Q`
of `S Q` with local factors in universe `uV` whose local components are again irreducible and
admissible at every finite place.

4. The range of `Φ Q` lies in its closure `Q`, so `cyclicScalarLowerPresentationFactor` (module
`Langlands.TraceFormula.CyclicScalarPresentationFactors`), which holds for presentations in every
universe, applies to `P Q` at every finite place, with the irreducibility of clause 3.

5. `cuspidalLocalSphericalCharacter` (module
`Langlands.TraceFormula.CuspidalLocalSphericalCharacter`) for `P Q` at `p` gives a character `χ'`
with `IsSatakeCharacter F_p r ((P Q).spectralSystem.eigenvalues p hp) χ'` and, for every `x`,
`HasSphericalScalar` for the local component at `p` with scalar `χ' x`. Clause 4 turns
`Tr_p(baseSpectralFiniteTest K n p t)` into the trace of the local component on `t` for
`finiteIntegralHaar K n p`; these are twisted traces against the identity
(`twistedDistribution_one`), and `HasSphericalScalar`, for this measure, which gives `GL_n(𝒪_p)`
mass one (`finiteIntegralHaar_self`), gives
`Tr_p(baseSpectralFiniteTest K n p (finiteSphericalTest p r x)) = χ' x * Tr_p(u)`, where `u` is
the pullback of the characteristic function of `GL_n(𝒪_p)`
(`FiniteAdelicGL.localIntegral K n p`). At `x = 1` the pullback of the spherical test is `1_p`
(`baseSpectralSphericalTest_one` and `baseSpectralSphericalTest_eq_baseSpectralFiniteTest`) and
`χ' 1 = 1`, so `Tr_p(1_p) = Tr_p(u)`. The hypothesis then gives
`Tr_p(1_p) * χ x = Tr_p(1_p) * χ' x` for every `x`; cancelling `Tr_p(1_p) ≠ 0` gives `χ = χ'`,
and `χ` carries the Satake label of `χ'`.
