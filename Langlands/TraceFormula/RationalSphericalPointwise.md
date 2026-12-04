# The spherical fundamental lemma from the global trace inputs

## Statement

The module `Langlands.TraceFormula.RationalSphericalPointwise` defines the
proposition

```
FundamentalLemmaFromTraceInputsStatement.{u, v} :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{0} →
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{0, 0} →
  Langlands.BaseChange.FundamentalLemmaStatement.{u, v}
```

and proves it as `fundamentalLemmaFromTraceInputs`. The conclusion is the
fundamental lemma for unramified cyclic base change of `GL_n` for every
element of the spherical Hecke algebra (Arthur–Clozel 1989, Ch. 1,
Theorem 4.5; Henniart–Lemaire 2011, I.6.6), at both universe parameters.
The two hypotheses are propositions of the Library, taken for number fields
in `Type`:

* `GeneralLinearBaseChangeGlobalMatchingStatement`: global matching of the
  elliptic orbital integrals of factorizable tests with concordant local
  factors (Arthur–Clozel, Ch. 1, §4; Henniart–Lemaire, II.6.2–II.6.6);
* `WeilGeneralLinearCuspidalLocalTwistedTraceStatement`: at a place of `K`
  with one place of `L` above it, the twisted trace on a cuspidal summand of
  `Res_{L/K} GL_n` factors through the twisted character of its local
  component (Henniart–Lemaire, II.6.5).

The module does not prove these two propositions. The corresponding
factorization for ordinary traces,
`GeneralLinearCuspidalLocalComponentTraceStatement` (at a finite place the
trace on a cuspidal summand of `GL_n` factors through the character of its
local component), is not a hypothesis: `fundamentalLemmaFromTraceInputs`
supplies it by the Library theorem `generalLinearCuspidalLocalComponentTrace`
at universes `0, 0`. Everything else used is a theorem as well: in
particular the simple trace comparison
`generalLinearBaseChangeTraceComparison`, the realization
`weilGeneralLinearCuspidalSummandRealization`, the adelic comparison
`generalLinearWeilAdelicTwist`, `parabolicDynamic` and
`compactSpace_adeleQuotient`.

## Proof

### Reduction to one rational norm pair

`fundamentalLemmaFromRationalConcordance` reduces the fundamental lemma to
`RationalSphericalConcordanceNearEllipticStatement`: concordance of a
spherical function and its base change at the local images of rational
norm pairs of a cyclic extension `L/K` of number fields that realizes the
local extension `E/F` at a place `v₀`. The theorem
`rationalSphericalConcordanceNearElliptic_of_auxiliaryPairs` reduces that
statement to `RationalSphericalConcordanceAtAuxiliaryPairStatement`, in
which two further finite places are given, both split in `L`, with a
splitting that carries `id ⊗ σ` to the cyclic shift: `vCusp`, with a fixed
matching pair consisting of a split tensor and a convolution product whose
constant terms vanish and whose ordinary orbital integral at the rational
norm `γ` is nonzero, and `vEll`, where `γ` is regular elliptic. The private
theorem `rationalPointwise_of_globalTraceInputs` proves this last
statement from three hypotheses: the two hypotheses of the module and the
ordinary local trace factorization, which `fundamentalLemmaFromTraceInputs`
supplies by `generalLinearCuspidalLocalComponentTrace`. The rest of this
page describes that private theorem.

Notation: `n = r + 1`, `G = GL_n` over `K`, `W = Res_{L/K} GL_n`, `l = m + 1`
the degree, `τ` the automorphism of `W` given by the generator `σ_K`,
`(δ, γ)` the rational norm pair, and `e_F`, `e_E` the bicontinuous
isomorphisms of the completions at `v₀` with `F` and `E`.

### Central data and measures

`cyclicComparisonMeasureSetup` gives the scalar torus `G_m` with its central
maps to `G` and `W`, the properties of the character restrictions, right
and inversion invariance of the Haar measures, and the facts that the
adelic automorphism of `τ` preserves the adelic Haar measure, the positive
rational subgroup and the quotient measure. `rationalNormPairCentralizers`
identifies the rational points of `(δ, γ)` in the norm-one subgroups and
shows that their ordinary and twisted centralizers are commutative.

At each infinite place the matrix group carries the Haar measure
`infiniteMatrixHaar`. `splitAdelicInfiniteFactors` supplies Haar measures
on the upper archimedean groups and continuous compactly supported
archimedean tests on both sides that are positive on the image of `γ`,
symmetric (`f(a⁻¹) = conj f(a)`), compatible with the twist, and whose
convolution powers match place by place. `adelicComplementaryHaar` chooses
finite Haar measures whose products with the archimedean ones are the
adelic Haar measures.

### Finite tests

`rationalFinitePlaceTests` enlarges `{v₀, vCusp, vEll}` to a finite set `s`
of finite places outside of which `(δ, γ)` is integral and the unit
elements are concordant. `baseChangeFiniteIntegralTopology` gives the
integral subgroups on both sides the properties needed for finite Schwartz
tensors. `rationalFiniteMatchingFamily` chooses Haar measures and
concordant local tests at all finite places. At `vCusp` it keeps the given
matching pair (the split tensor and the convolution product), with the
given measure on the lower side and the transport of the given measure along
the splitting on the upper side; that ordinary factor is not claimed to be nonnegative, and the
construction uses instead its nonzero orbital integral at `γ`. At every
finite place `v ≠ vCusp` the ordinary test is nonnegative and takes the
value one at the local image of `γ`.

At `v₀` the tests are indexed by
`DistinguishedTraceTestIndex E r = Option (StrictWeight n ⊕ SphericalHeckeAlgebra E r)`:

* `none` is a calibration pair from `distinguishedLocalCalibration`,
  concordant, with ordinary value one at the image of `γ` (the private
  theorem `distinguishedConcordantFiniteFamilies`);
* a strict weight gives the regular elementary pair
  `regularElementaryBaseChangeTests`;
* a spherical element `φ` gives the pair `(φ, b φ)`.

The measures at `v₀` are the pullbacks of `sphericalHaar`. The calibration
and elementary pairs are concordant; the spherical pair is the one whose
concordance is to be proved. `exists_levels_fix_traceTests`, from
`baseChangeTestLevel`, gives compact open subgroups under which all tests
of the family are bi-invariant.

At `vEll`, `rationalCutoffTestSelection` replaces the local pair by a
concordant pair of cutoff tests: an ordinary test, conjugated so that it is
positive at the image of `γ`, and a split tensor on the upper side, both
supported in the regular elliptic locus. It also proves that, for the
adelic tests built below, a rational element with a nonzero ordinary
(respectively twisted) orbital average is conjugate to `γ` (respectively
twisted conjugate to `δ`). `concordantFiniteFamily_update` records that
replacing the factors at `vEll` keeps the family concordant.

`ordinaryFiniteTensorLevels` and `weilFiniteTensorLevels` assemble the
finite factors into elements of the Hecke algebras of the finite adelic
groups, bi-invariant under common levels, and
`adelicPeriodicSmoothingLevel` shrinks the upper level so that the
normalized level indicator is fixed by `τ`. `fixedLevelCuspidalTraceClass`
shows that the two level operators on the cuspidal spaces are trace class.

### Adelic tests

For an index `j` and `k ≥ 0` the adelic tests are
`adelicSmoothingWeight` of the archimedean factor, the finite tensor and
`k`. `ordinarySmoothingMatrixFactors_factorization` and
`weilSmoothingMatrixFactors_factorization` exhibit them as restricted
tensors of the local matrix factors: convolution powers at the infinite
places, the chosen tests at `s`, and unit elements elsewhere. From the
factor at `vCusp`, the vanishing of constant terms gives vanishing of all
integrals over unipotent radicals of proper rational parabolic subgroups
(`ordinaryAdelicFactorization_radicalVanishing` and
`weilAdelicFactorization_radicalVanishing`), and the factor at `vEll`
confines the support (`ordinaryAdelicFactorization_ellipticSupport`) to
elements that are regular elliptic at `vEll`, respectively whose norm is
regular elliptic at the place of `L` above `vEll` selected by
`splitWeilNormProjection`.

### Trace identities

`ordinaryTensorCalibrationTrace` shows that the trace of the ordinary
calibration test on the cuspidal space is nonzero. Its premises are
supplied here: the test is isolated at the rational orbit of `γ`, the
cuspidal factor has a nonzero local orbital integral
(`rationalCuspFactor_nonvanishing`), and the other factors are nonnegative
and positive at `γ`.

`uniformConcordantSmoothingMoments`, applied to the global matching
hypothesis and `generalLinearBaseChangeTraceComparison`, gives one real
constant `c > 0`, fixed before the index is chosen, with the following
property. For an index `j` write `A_W(j)` for the compression to the
cuspidal space of `W` of the twisted action of the weight of the upper
finite test of index `j` (exponent `0`, one archimedean factor), `A_G(j)`
for the action of the corresponding lower weight on the cuspidal space of
`G`, and `T_W`, `T_G` for the two level operators. For the calibration
index and every elementary index `j` and every `k ≥ 0`,

`tr(A_W(j) T_W^(k+1)) = c · tr(A_G(j) T_G^(k+1))`,

the adelic tests of these moments having `k + 1` as exponent. At `k = 0`
this is the identity `tr(A_W(j) T_W) = c · tr(A_G(j) T_G)` with one level
operator on each side; for the calibration index it is the identity used
below.

`cuspidalSphericalTraceComparison`, applied to the ordinary and the twisted
local trace factorizations and `weilGeneralLinearCuspidalSummandRealization`,
takes all these elementary moments (every strict weight, every `k ≥ 0`)
and gives, for every spherical `φ`, the identity with one level operator on
each side, `tr(A_W(φ) T_W) = c · tr(A_G(φ) T_G)`. Its remaining premises
are discharged here: trace class of the level operators,
compactness and multiplicity one on the upper cuspidal space
(`weilCuspidalSpectralTransport`), invariance of the levels, and the
factorization of the upper finite tensor into its factor at `v₀` and a
common exterior (`finiteSchwartzTensorExterior`).

### Extraction of the local identity

`rationalCalibrationTransport` reduces the concordance of `(φ, b φ)` at the
local image of `(δ, γ)`, in the fields `F` and `E` with `sphericalHaar`, to
the same comparison for the local points of `G` and `W` at `v₀` with any
compatible quotient measures, given that the calibration pair is concordant
there. `calibratedSingleOrbitSmoothingTrace` is applied to the two indices
`none` (calibration) and the spherical one. Its inputs are: the two pairs
of adelic tests agree at all places of `S` other than `v₀`; the
positive-torus averages of the adelic tests with exponent `1` have nonzero
values only on the rational (twisted) conjugacy class of `γ` (of `δ`), by
the orbit isolation at `vEll`; the centralizers of the rational pair are
commutative; the two trace identities with one level operator on each side
hold with the same constant `c`; and the ordinary calibration trace is
nonzero.

By the orbit isolation each trace is the single geometric term of the
adelic test with exponent `1`: the covolume of the rational centralizer
times the orbital integral, at the rational point, of the positive-torus
average of that test. Factoring the
tests at `v₀` writes, for each index `j`,

`tr(A_G(j) T_G) = a_G · O_G(j)`, `tr(A_W(j) T_W) = a_W · O_W(j)`,

where `O_G(j)` and `O_W(j)` are the local ordinary and twisted orbital
integrals at `v₀` of the factors of index `j`, and `a_G`, `a_W`, the same for
both indices, are the centralizer covolume times the orbital factor away
from `v₀` on the respective side. For the calibration index, the nonzero
ordinary trace and the local equality `O_W(none) = O_G(none)` give
`a_W = c · a_G` and `c · a_G ≠ 0`; substituting into the spherical trace
identity gives `O_W(φ) = O_G(φ)`, the orbital identity for the spherical
pair at `v₀`. This computation is `calibratedTraceExtraction`, which
`calibratedSingleOrbitSmoothingTrace` reaches through
`calibratedAdelicTensorTrace` and `normOneFinitePlaceCalibratedTrace`.
`normOneFinitePlaceDecomposition_symm_fst` identifies the local components
of the rational points with the projections used in the transport.

### Implementation

Multiplicity one on the cuspidal space of `W` (two isomorphic irreducible
closed summands are equal) is the private theorem
`weilCuspidalMultiplicityForSphericalComparison`, the second component of
`weilCuspidalSpectralTransport`. It is proved by the private theorem
`weilCuspidalMultiplicityOne`, which has the same statement and is used in
`rationalPointwise_of_globalTraceInputs`.

`weilCuspidalMultiplicityOne` and `rationalPointwise_of_globalTraceInputs`
are elaborated in the sections `SphericalComparison` and
`SphericalAssembly`. There `AffineWeil.groupScheme` is locally irreducible,
and two private theorems are local instances: `sphericalWeilAffine` (the
underlying scheme of `cyclicWeilGroup K L n` is affine) and
`sphericalWeilFiniteType` (its structure morphism is locally of finite type),
both proved by instance search before the definition is made irreducible.
So the instance arguments in the statement of `weilCuspidalMultiplicityOne`
are these two theorems. `weilCuspidalMultiplicityForSphericalComparison` is
stated between the two sections, with the instances that the global search
finds; the two statements differ only in these proofs of propositions.

In `rationalPointwise_of_globalTraceInputs` the large Library theorems whose
types are named propositions (`rationalNormPairCentralizers`,
`rationalCutoffTestSelection`, `fixedLevelCuspidalTraceClass`,
`ordinaryTensorCalibrationTrace`, `cuspidalSphericalTraceComparison`,
`calibratedSingleOrbitSmoothingTrace`) are first introduced as hypotheses
and their propositions unfolded (`unfold … at`). They, and
`uniformConcordantSmoothingMoments`, are then applied to their arguments
in groups, with instance arguments from `cyclicComparisonMeasureSetup`
passed explicitly. The local tactic `reducibly` runs such a step with
unification restricted to reducible definitions and instances
(`with_reducible_and_instances`, with
`backward.isDefEq.respectTransparency` set). For the premise of
`cuspidalSphericalTraceComparison` that factors each upper finite test into
its factor at `v₀` and the common exterior, the evaluation given by
`weilPlaceTensorTest_finite_eq_local_mul_exterior` is unfolded through
`upperTraceTest` (`dsimp only`) and then matched with the premise in this
restricted form.

## Sources

The argument is the global proof of the fundamental lemma by the simple
trace formula with a cuspidal test at one auxiliary place and a small
elliptic support at another: Arthur–Clozel (1989), Ch. 1, §4 and Theorem
4.5 with §§5–6, and Henniart–Lemaire (2011), I.6.6–I.6.9 (printed
pp. 47–51; I.6.8–I.6.9 contain the spectral replacement and the local
extraction from the isolated weighted traces) and II.6.3–II.6.6. The
calibration by one concordant test with nonzero trace, in place of a
separate computation of the global constant, is specific to this
implementation.
