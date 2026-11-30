# Cuspidal presentations of the ordinary summands of a cyclic scalar spectrum

Module `Langlands.TraceFormula.CyclicScalarLowerSummandPackage`, namespace
`Langlands.TraceFormula`. It states `CyclicScalarLowerSummandPackageStatement` and proves it as
`cyclicScalarLowerSummandPackage`. The module repeats the instance and notation header of
`Langlands.TraceFormula.CyclicScalarPresentationFactors` (whose instances are private there), so
that its statement is written in the same terms as `CyclicScalarLowerPresentationFactorStatement`.

## Context

The parameters are those of `CyclicScalarPresentationFactors`: number fields `K L : Type u` with
`L` finite over `K`, a natural number `r` (`n = r + 1`), `σ : L ≃ₐ[K] L`, families of measures
`mF a` on `GL_n(K_a)` for the infinite places `a` of `K` and `mL b` on `GL_n(L_b)` for the
infinite places `b` of `L` (arbitrary measures: no Haar hypothesis is made on them), fixed scalar
cuspidal spectra `D : CyclicScalarCuspidalSpectra K L r σ` and a supplied structure of factored
spectra `C : CyclicScalarFactoredSpectra K L r σ mF mL D`, built with the product measures of
`mF` and `mL` at the infinite places; moreover the adele quotient of `K` is compact. The
statement does not construct `C`: the Library's proposition `CyclicScalarFactoredSpectraStatement`,
which produces such a structure, is where the measures `mF a` and `mL b` are assumed to be Haar
measures, and the statement here holds for every `C` whatever the measures are.

- `SF` is the full almost-everywhere cuspidal subspace of `L²` of the quotient of
  `GL_n(𝔸_K)` by the positive real scalars and the rational points (for the centre `Gₘ` and the
  scalar torus `zF`), and `D.ordinary` is a set of closed irreducible invariant subspaces of `SF`
  (`D.ordinary_irreducible`).
- For `Q : D.ordinary`, `C.lower Q` are restricted trace factors of the summand `Q`: at every
  finite place `v` an admissible representation `(C.lower Q).ρ v` of the points of `GL_n` at `v`.
- `μF v = baseSpectralFiniteHaar K n v` is the Haar measure on these points transported from
  `finiteIntegralHaar K n v`, the Haar measure on `GL_n(K_v)` giving `GL_n(𝒪_v)` mass one, and
  `baseSpectralFiniteTest K n v f` is a test `f` on `GL_n(K_v)` pulled back to these points.

## Statement

There are, for every `Q : D.ordinary`, a cuspidal operator realization
`R Q : CuspidalOperatorRealization K r`, a spectral presentation
`P Q : CuspidalSpectralPresentation.{u, u} (R Q)` and a linear map `Φ Q : (R Q).Space →ₗ[ℂ] SF`
such that:

1. for every vector `f` of `R Q`, `IsGeneralLinearFormClass K r Z zF (Φ Q f).val
   ((R Q).realization.toContinuous f)`: the `L²` class `Φ Q f` is the class of the function of
   `f`, descended to the quotient;
2. the closure of the range of `Φ Q` is `Q`;
3. for every finite place `v`, the local component `(P Q).localComponent v` is irreducible and
   admissible;
4. `R Q` has a unitary central character (`HasUnitaryCentralCharacter`);
5. `Q ↦ (R Q).isoClass` is injective: different summands have inequivalent realizations;
6. for every finite place `v`, every admissibility proof `hπ` of the local component
   `π = ((P Q).localComponent v).representation` and every Schwartz–Bruhat function `f` on
   `GL_n(K_v)`,
   `Character.distribution (μF v) ((C.lower Q).ρ v) _ (baseSpectralFiniteTest K n v f) =
   Character.distribution (finiteIntegralHaar K n v) π hπ f`;
7. for every finite place `p` outside the exceptional set of `P Q`
   (`hp : p ∉ (P Q).spectralSystem.exceptional`), with `F_p = CompletionPadic.padicField p`,
   there is a homomorphism `χ : SphericalHeckeAlgebra F_p r →ₐ[ℂ] ℂ` such that
   - `IsSatakeCharacter F_p r ((P Q).spectralSystem.eigenvalues p hp) χ`;
   - `‖χ h‖ ≤ ∫ ‖h g‖ d(sphericalHaar F_p r)(g)` and `χ (star h)` is the complex conjugate of
     `χ h`, for every `h`;
   - `HasSphericalScalar ((P Q).localComponent p).representation
     (FiniteAdelicGL.localIntegral K n p) (fun g => h g) (χ h)` for every `h`;
   - for every `h` and all Schwartz–Bruhat functions `t`, `u` on `GL_n(K_p)` with `t g = h g`
     and `u g` the value at `g` of the characteristic function of `GL_n(𝒪_p)`
     (`FiniteAdelicGL.localIntegral K n p`),
     `Character.distribution (μF p) ((C.lower Q).ρ p) _ (baseSpectralFiniteTest K n p t) =
     χ h * Character.distribution (μF p) ((C.lower Q).ρ p) _ (baseSpectralFiniteTest K n p u)`.

The statement holds for every ordinary summand; no summand is excluded.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, printed p. 55 (PDF p. 69), before (6.2): the representations of the
ordinary trace formula are separated "by using their components at infinity and their Hecke
eigenvalues", the right-hand side of (6.2) being a sum of traces of cuspidal representations
of `G(𝔸)`. The statement collects, for each cuspidal summand of the ordinary side, the global
and local data this separation uses: a realization of the summand by cusp forms
(`generalLinearCuspidalSummandRealization`, after Getz–Hahn, Theorem 9.7.3), multiplicity one
(`cuspidalOperatorMultiplicityOne`, after Piatetski-Shapiro and Shalika, as in Cogdell 2004,
p. 202), the identification of the local factors of the summand with the local components of a
presentation, and the spherical characters at the unramified places. For these characters,
Arthur–Clozel (1989), Chapter 1, §4.2, printed p. 37 (PDF p. 51), identifies the spherical Hecke
algebra with the symmetric Laurent polynomials on the complex diagonal torus (the Satake
isomorphism), so that its characters are the evaluations at unordered parameters; clause 7
records this label as `IsSatakeCharacter`: on the characteristic function of the standard
double coset `GL_n(𝒪_p) ϖ^{(i)} GL_n(𝒪_p)` (`0 ≤ i ≤ n`, `ϖ^{(i)}` diagonal with `i` entries a
uniformizer `ϖ` and the others `1`), `χ` takes the value `q^{i(n-i)/2} e_i(s)`, where `q` is the
cardinality of the residue field at `p`, `s` are the eigenvalues of `P Q` at `p` and `e_i` is the
`i`-th elementary symmetric function. The statement is a derived form of these inputs.

## Proof

1–2. For each `Q`, `D.ordinary_irreducible` says that `Q` is nonzero, closed, invariant and
minimal; `generalLinearCuspidalSummandRealization` (module
`Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationProof`) gives `R Q` and `Φ Q`
with the form classes and the closure of the range equal to `Q`.

3. `cuspidalIrreducibleAdmissibleFiniteSliceExistence` (module
`Langlands.Automorphic.CuspidalAdmissible.Existence`) gives an irreducible admissible finite
slice of `R Q`, and `CuspidalOperatorRealization.exists_presentation_of_finiteSlice` (module
`Langlands.Automorphic.CuspidalSlicePresentation`) a spectral presentation, with factors in the
form-space universe, whose local components are irreducible and admissible at every finite place.

4. By the form classes of clause 1, the function of every vector descends to the positive
quotient, so `hasUnitaryCentralCharacter_of_isGeneralLinearFormClass` (module
`Langlands.Automorphic.GeneralLinearFormClassUnitaryCentralCharacter`) applies.

5. If `(R Q₁).isoClass = (R Q₂).isoClass`, the realizations are equivalent
(`CuspidalOperatorRealization.isoClass_eq_iff`), so they have the same underlying realization by
multiplicity one (`cuspidalOperatorMultiplicityOne`, module
`Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof`). Then every vector of `R Q₁` has
the function of a vector of `R Q₂`; the continuous functions in their form classes have the same
pullback, hence agree (`positiveQuotientContinuousPullback_injective` and injectivity of
`continuousGeneralLinearEquiv`), so the two `L²` classes are almost everywhere equal and the
images under `Φ Q₁` and `Φ Q₂` coincide. The ranges of `Φ Q₁` and `Φ Q₂` are therefore equal,
and so are their closures `Q₁` and `Q₂`.

6. The range of `Φ Q` lies in `Q` by clause 2, so `cyclicScalarLowerPresentationFactor` (module
`Langlands.TraceFormula.CyclicScalarPresentationFactors`) applies at every finite place, with the
irreducibility of clause 3.

7. `cuspidalLocalSphericalCharacter` (module
`Langlands.TraceFormula.CuspidalLocalSphericalCharacter`) for `P Q` at `p` gives `χ` with the
Satake label and `HasSphericalScalar`, and, by clause 4, the bound and the conjugation property.
For the last identity, clause 6 turns both traces into traces of the local component for
`finiteIntegralHaar K n p`; these are twisted traces against the identity
(`twistedDistribution_one`), and `HasSphericalScalar` for the measure `finiteIntegralHaar K n p`,
which gives `GL_n(𝒪_p)` mass one (`finiteIntegralHaar_self`), relates them by the factor `χ h`.
