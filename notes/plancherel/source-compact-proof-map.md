# Waldspurger's Plancherel formula at the source compact

This note records the declarations for Chapters VII and VIII and their
structural and analytic inputs in Library commit
`dc408dd10acc098d29e431ecd70be127ac6e4090`. The row for the second assertion
of VII.2.5, the end of the Assembly section and the dependency audit were
checked at Library commit `8cb6e28d2428ddb8de722ccfdd0a722afe382381`. The earlier chapter-by-chapter
source map and actual-point ledger give the preceding constructions and
original-source locators. [Source map](waldspurger-source-map.md)
· [Actual-point ledger](actual-point-ledger.md)

The source is J.-L. Waldspurger, *La formule de Plancherel pour les groupes
p-adiques (d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
registered as `waldspurger-2003-plancherel` with SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
Page numbers below are printed pages. Subtract 234 for the one-based PDF
page. [Waldspurger (2003)](https://doi.org/10.1017/S1474748003000082)

Module names in the proof tables are relative to
`Langlands.HarmonicAnalysis.HarishChandraSchwartz`. Declaration names with the
prefixes `CompactData.`, `LeviModel.`, `SourceMeasure.`, `GlobalForm.`,
`GlobalSynthesis.`, `Association.`, `WavePacketPairing.` or `FourierInversion.`
are relative to the
`Langlands.HarishChandraSchwartz.RationalSemistandard` namespace.

## Structure and normalization

The source fixes a maximal split torus and a special maximal compact
\(K\) at a point of its apartment. It uses \(G=PK\) for each semistandard
parabolic \(P=MU\) and gives every closed algebraic subgroup \(H\) the left
Haar measure with \(\operatorname{mes}(H\cap K)=1\) (I.1, p. 240). The
source propositions quantify over an actual connected reductive group over a
nonarchimedean local field, a maximal split torus, a generic reference
cocharacter, and such a compact with the minimal-parabolic Iwasawa pair.
The field and complex representation carriers have independent universes.
`WeakExpansion.IsSpecialVertexCompact` requires a centralizer datum,
apartment axioms, bounded open stabilizers, and a special vertex whose
compact equals \(K\) and has `SpecialCompactProperties`. The weaker
`WaldspurgerSourceNormalization.IsSourceCompactAt` requires compact-open
maximality and an Ω-compatible apartment for the same torus, with \(K\)
equal to its compact subgroup at a special vertex. The scope of each compact
hypothesis is recorded in the paired pages of the propositions.

| Renard Chapter V rows | Data and consumers | Realization used here |
| --- | --- | --- |
| S01 (V.1) and S04 (V.2.1) | `IsNonarchimedeanLocalField`, `rationalPointTopology` and closed `MatrixRepresentation`. The topological instances enter the integrals and Schwartz spaces. A closed representation `ρ` gives `rationalHeight ρ` (I.1, p. 242). | `rationalPoint_isTopologicalGroup`, `rationalPoint_t2Space`, `rationalPoint_locallyCompactSpace` and `rationalPoint_secondCountableTopology` in `Langlands.AlgebraicGeometry.PointTopology`. The closed affine embedding theorem is `affineLinearEmbeddingStatement`. `rationalCompactHeightAdaptation` supplies a conjugate embedding with \(K\) in its integral subgroup for arguments that require it. |
| S03 (V.2.1), S05–S12 (V.2.2, V.3) and S15 (V.4.2) | The actual maximal split torus, character and cocharacter lattices, relative roots, semistandard parabolic, Levi and radical, and relative Weyl group. The weights and association classes use the finite parabolic fibers and Weyl actions. The rank induction and Fourier cutoff use the inherited maximal split torus and actual inclusion of each Levi. | `Langlands.GroupScheme.semistandardSpectralDynamicCoverage` supplies cocharacter presentations and `Langlands.GroupScheme.semistandardSpectralFiberFiniteness` supplies finite parabolic fibers. `CompactData.atMinimalIwasawa` constructs the coefficient pictures at \(K\). `semistandardLeviCompactTraceWithVertex` realizes the compact on the actual Levi, with the inherited torus and the literal trace of \(K\). |
| S19 (V.5.1) | `SpecialCompactProperties`, `BruhatTits.Iwasawa.ParabolicPointProductFamily`, `FiniteCartanCovering` and `StandardLeviCartanCovering`. The parabolic products enter induction, the Haar formulas and the coefficient pictures. The Cartan coverings enter the \(\Xi\), rapid decay and constant-term estimates. | At the prescribed torus and generic cocharacter, `hasSpecialPacketCompact` supplies one special-vertex compact with the parabolic products, simultaneous basis and both ambient and standard Levi Cartan coverings. Its `specialPacketCompact` uses the root-valuation building and the positive-depth Moy–Prasad basis. |
| S20–S23 (V.5.2) | `SimultaneousStandardBasisAt` encodes a basis normal under the common compact, parabolic Iwahori factorization, and the expanding and contracting radical clauses. The simultaneous basis enters Casselman asymptotics and the \(\Xi\) estimates. | The same `hasSpecialPacketCompact` supplies this basis at its selected compact by `simultaneousStandardBasisAt_of_doubleRootFiltration`. |

The row identifiers and the original citations are given in the Chapter V
ledger. The table records the realizations used by the source-compact
constructions. In particular, existence at a selected compact and the laws
for a prescribed compact are distinct assertions. [Renard Chapter V ledger](../renard/chapter-v-structural-inputs.md)

- `Langlands.Plancherel.RationalDynamicSource.ambientHaar K hK` has mass one on \(K\).
  `LeviModel.sourceQuotientHaar` has mass one on the image of \(M\cap K\)
  in the quotient by the split center. `LeviModel.sourceQuotientHaar_isInvInvariant`
  verifies invariance under inversion for a split component. The
  Iwasawa and open-cell coordinate formulas use the inverse conjugation
  modulus of the radical in the order \(u m k\) and \(u m \bar u\),
  respectively, under the projection stability of \(P\cap K\).
  `lintegral_eq_iwasawa_source_order_of_limit_stable` and
  `lintegral_eq_source_order_of_limit_stable` implement I.1 (2), p. 240.
  `sourceConstantParabolicIndependence` supplies the fixed-Levi agreement
  of the constant used to change the synthesis indexing as in VII.2.4.
- Give the split component's unitary unramified character group
  \(\operatorname{Im} X(A_M)\) probability Haar. Give
  \(\operatorname{Im} X(M)\) its probability Haar multiplied by the
  cardinality of the kernel of restriction to \(\operatorname{Im} X(A_M)\).
  `SourceMeasure.normalizedOrbitMeasure` transports the resulting orbit
  measure from the intrinsic Levi. The orbit measure is the pushforward
  of the scaled measure on \(\operatorname{Im} X(M)\) under the twisting
  map, divided by the cardinality of the base representation's unitary
  unramified self-twist group. `RationalCharacterHaar` proves local
  measure preservation for restriction (I.1, p. 239) and
  `RationalNormalizedOrbitMeasure` proves it for the twisting map
  (VI.3, p. 302). A split component's valuation image has finite index by
  `finiteIndex_splitValuationImage_of_isSplitComponent`.
- `packetsAtCompact` constructs the packet data from a cocharacter
  presentation at each semistandard index, a Haar measure on each
  split-central quotient and the dynamic parabolic products at \(K\).
  It uses the orbit representative's square integrability and
  `actualOppositeFullDomainContinuation` for the two opposite
  intertwiners. `rationalSemistandardDensitySign` proves nonnegativity
  and dense positivity of the resulting unitary density. The invariance of
  this density under a change of parabolic enters a further comparison in
  VII.2.4.

## Actual synthesis and Fourier family

`RationalWeights` gives the weights `rationalXi` and `rationalHeight` and
the space `RationalSchwartzSpace`. The map `rationalSchwartzOfTestFunction`
from locally constant compactly supported functions is injective and has
dense range by `rationalSchwartzOfTestFunction_injective` and
`denseRange_rationalSchwartzOfTestFunction`. `rationalXiUpperBound` and
`rationalXiSquareIntegrable_of_upperBound` give the square-integrable
weight used in the Fourier operator, with the simultaneous basis and Cartan
covering as in II.1.5, p. 252. `temperedInductionAt` supplies the tempered
coefficient hypothesis at a closed height and a compact with the special
compact properties (III.2.3, pp. 266–267).

`GlobalSynthesis.componentPacket` integrates the coefficient of a smooth
orbit section against the density and the orbit measure.
`GlobalSynthesis.sourceWeight` is
\(c(G\mid M)^{-2}\gamma(G\mid M)^{-1}|W^M|/(|W^G||P(M)|)\).
`GlobalSynthesis.weightedSynthesis` sums these weighted packets over the
finite support. `GlobalSynthesis.invariantSynthesis` is its Schwartz-valued restriction,
with Schwartz membership as a hypothesis. Component continuity implies
that hypothesis by `GlobalSynthesis.schwartzMembership_of_componentContinuity`
(VI.3.1, pp. 302–305).

`rationalSemistandardFourierFamily` takes an actual Schwartz function to the
dependent product over all semistandard spectral indices and twist orbits.
Its component is the tensor from the normalized induced operator of
\(\check f\), scaled by the formal degree, with the weight, modular
normalization and tempered coefficient inputs (VII.1, pp. 313–314).
`rationalSemistandardFourierFamilySmoothness` proves membership in each
coherent smooth component space from that component's
`RationalSemistandardFourierAnalyticInputs`. The theorem
`RationalSemistandard.fourierAnalyticAt` supplies these inputs for Haar
measures of mass one on \(K\), \(M\cap K\), and \(U\cap K\), respectively.
Its `RationalSemistandard.FourierAnalyticAtStatement`
uses a connected reductive group, a maximal split torus with a generic
reference cocharacter, a compact open \(K\) with the minimal Iwasawa pair
and `SpecialCompactProperties`, a closed matrix realization, a compact
picture at \(K\), and square integrability of the inducing representation
modulo the specified central subgroup with its Borel quotient Haar.
Passing from these component memberships to
`rationalSemistandardFourierThetaSmoothFamily` also requires a proof of
finite support.
`rationalSemistandardFourierCovariance_of_fiberTransport`, with
`rationalSemistandardFourierFiberTransport`, supplies the equivariance
needed for the invariant lift (VII.1.4, p. 317).

## VII.2.4, VII.2.5 and VIII.1

| Source | Published statement or proof | Dependencies and scope |
| --- | --- | --- |
| VI.3.1 (pp. 302–305) | `RationalSourceComponentContinuityStatement` in `RationalSourceSynthesisInputs`; `rationalSourceComponentContinuity` in `RationalSourceComponentContinuityProof` | The module states component continuity into the actual Schwartz space at the common compact, and the proof module proves it. |
| VI.2.2 (p. 298), VIII.2.2–3 (p. 322) | `rationalSourceProperPacketIntegrability` and `rationalSourceProperOrbitSymmetry` | The first proves the product integrability for the two translated cuspidal tests against proper packets. The second proves the proper-orbit comparisons for inversion via contragredients, complex conjugation and unitary unramified twists, preserving measure, formal degree and density, together with real-valued density. |
| VII.2.5, second assertion (p. 320) | `RationalSourceSynthesisInverseStatement` in `RationalSourceSynthesisInputs`; `rationalSourceSynthesisInverse` in `RationalSourceSynthesisInverseProof` | The module states the identity of the Fourier family of the synthesis of each invariant section with that section, and the proof module proves it. The isometry reduction takes this identity as a premise. The source invokes VII.2.1–3 and VII.1.4. `RationalSemistandard.SourceSynthesisInverse.rationalSourceSynthesisInverse_of_inputs` (`RationalSourceSynthesisInverseAssembly`) derives the identity from VII.2.1 for the components of invariant families, VII.2.3 and the coverage of rational conjugacy of semistandard Levis by the relative Weyl group; it takes VII.1.4 from `rationalSemistandardFourierCovariance_of_fiberTransport`. At the source compact, VII.2.1 for the components of invariant families is `RationalSourceInvariantFourierWeylSumStatement` and VII.2.3 is `RationalSourceComponentVanishingStatement`, both in `RationalSourceWavePacketFourier`; `rationalSourceInvariantFourierWeylSum` (`RationalSourceInvariantFourierWeylSumProof`) and `rationalSourceComponentVanishing` (`RationalSourceComponentVanishingProof`) prove them, and `Langlands.GroupScheme.semistandardWeylConjugacyCoverage` (module `Langlands.GroupScheme.Rational.SemistandardWeylConjugacyCoverageProof`) proves the coverage. The two parts of VI.4.1 are `WavePacketPairing.NonconjugateConstantTermVanishingStatement`, proved by `WavePacketPairing.nonconjugateConstantTermVanishing` (`RationalSemistandardWavePacketConstantTermVanishingProof`), and `WavePacketPairing.CommonLeviConstantTermStatement` (`RationalSemistandardWavePacketConstantTerm`), proved by `WavePacketPairing.commonLeviConstantTerm` (`RationalSemistandardWavePacketConstantTermProof`) from `WavePacketPairing.commonLeviWeakIntegral` and `WavePacketPairing.commonLeviWeakIntegralIdentity`. The proof of VII.2.1 uses the second part. |
| VII.2 (1) (p. 319) and VII.2.5, first assertion (p. 320) | `rationalSourceSynthesisIsometryReduction` in `RationalSourceSynthesisIsometryProof` | Product integrability for every component and every Schwartz test follows from the uniform coefficient bound and square-integrable weight. Summing the component pairing gives the global pairing, and substituting the inverse identity gives the isometry. |
| VII.2.4 (p. 320) | `rationalSourceCoefficientTransport`, `rationalSourcePairingTransport`, and `Association.associationFormula_of_transport` | The first two prove the corresponding equalities along a compact Weyl lift. The association formula also uses fixed-Levi constant agreement, compact and intrinsic quotient Haar compatibility, semistandard dynamic coverage and finite fibers. `RationalSourceDensityTransportStatement` specifies the density comparison it takes as a premise, and `rationalSourceDensityTransport` (`RationalSourceDensityTransportProof`) proves it. `RationalSourceAssociationTransportStatement` (`RationalSourceAssociationTransport`) is the conjunction of the three transport statements. `Langlands.Plancherel.StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong` proves the ordered splitting for two cocharacters of the torus with the same zero roots, from Weyl representatives and parabolic factorization. The change of parabolic in \(j_P\) uses the identity of IV.3 (1), pp. 285–286. |
| VIII.2.1 (pp. 321–322) | `sourceProperFourierKernel` in `RationalSourceProperFourierKernelProof` | Vanishing of the proper Fourier family is equivalent to cuspidality, assuming source-normalized Fourier injectivity strictly below the ambient relative rank. The proof compares the translated constant terms with the actual Fourier operators on the proper Levis at the inherited compact and Haar scales. |
| VIII.4.1 (pp. 327–330) and the VIII.1 induction (pp. 320–321) | `RationalSourceSynthesisReductionStatement` and `RationalSourceRankInductionStatement`; `rationalSourceSynthesisReduction` in `RationalSourceSynthesisReductionProof` and `rationalSourceRankInduction` in `RationalSourceRankInductionProof` | The reduction takes the four wave-packet inputs above and targets both orbit finiteness and source Fourier injectivity below every bound, plus degree-zero operator existence at a special compact and integral closed height. The rank-induction statement takes the positive-rank projected-level step as premise and targets the two rank-indexed results. `rationalRankZeroDiscreteSeriesOrbitFiniteness` and `rationalStrictlyLowerRankSourceFourierInjectivity_one` give the rank-zero cases. `rationalSourceDegreeZeroCentralFiniteReduction` proves central-level finiteness at arbitrary compact Iwasawa pairs and closed heights from the source degree-zero operator existence. |
| VIII.1.2–3 (p. 321) | `rationalDiscreteSeriesOrbitFiniteness_iff_all_rank_bounds`, `finite_rationalSemistandardThetaFixed`, `rationalSemistandardFourierFiniteSupport_of_fixedFinite` | The first relates all rank bounds to the full group orbit-finiteness statement. The second uses actual orbit finiteness on every semistandard Levi, finite spectral geometry and the normal compact level fixed-vector comparison. The last turns finiteness of the compact-fixed index sets into finite support for each Schwartz Fourier family. |
| VIII.1.1 and VIII.1 (1)–(2) (p. 320) | `RationalSourceSynthesisSurjectivityReductionStatement`, proved by `rationalSourceSynthesisSurjectivityReduction` in `RationalSourceSynthesisSurjectivityProof`, and `FourierInversion.synthesisSurjectivity_iff_smoothSections_and_injectivity` | The source reduction states the result from the four wave-packet inputs. The equivalence proves the local assembly with actual Fourier injectivity and smooth finite-support Fourier families, using the inverse identity and covariance. `FourierInversion.fourierInversion_of_synthesisSurjectivity` yields the invariant Fourier lift and reconstruction from surjectivity and the inverse identity. |
| VIII.1 (3) (p. 320) | `RationalSourceCharacterInversionReductionStatement`, proved by `rationalSourceCharacterInversionReduction` in `RationalSourceCharacterInversionProof`, and `FourierInversion.characterInversion_of_fourierInversion` | The source reduction states the result from the four wave-packet inputs and the three transports. The local proof uses (1)–(2) and the association formula to turn the packets into the integrals of \(\mu(\omega)d(\omega)\theta^G_\omega(\lambda(g)\check f)\) by VII.1.1 (iii), p. 314. The conclusion quantifies over every choice of representatives, proves orbit-integrand integrability and finite support, and uses the associated coefficient \(c(G\mid M)^{-2}\gamma(G\mid M)^{-1}|\operatorname{Stab}(\mathcal O,M)|^{-1}\). |

## The standard integral compact of \(\mathrm{GL}_n\)

`generalLinearPacketCompact` combines the integral compact, Cartan,
simultaneous basis and source-vertex geometry proofs for the diagonal torus
and a strictly decreasing reference cocharacter. Its open subgroup has
underlying subgroup exactly the integral points of `standardIntegralModel`.
The parabolic products, simultaneous basis, and ambient and Levi Cartan
coverings all use this subgroup. `generalLinearIntegralCompact` supplies
the special compact properties and the minimal Iwasawa pair at the same
integral points.

`GeneralLinearSourcePlancherelStatement` takes these compact properties as
conclusions and gives the isometry, inverse identity, surjectivity with
Schwartz membership, and character inversion with the tempered coefficient
and square-integrable weight witnesses. It quantifies over the closed height
and the compatible split components, quotient measures, coefficient
pictures, section comparisons and packet data. The separate proposition
`GeneralLinearSourcePlancherelReductionStatement` takes the general
source-compact versions of VI.3.1, the two assertions of VII.2.5, VIII.1.1
and VIII.1 (3) as its five premises.
`generalLinearSourcePlancherelReduction` in `GeneralLinearSourcePlancherelProof`
proves this reduction.

`GeneralLinearSourcePlancherelRealizationStatement` (module
`GeneralLinearSourcePlancherelRealization`) asserts, for every nonarchimedean
local field, every \(n\) and every strictly decreasing reference cocharacter
of the diagonal torus, the existence of source-normalized data
(`RationalSourceFourierData`) on the diagonal torus with that cocharacter,
whose compact has underlying subgroup the integral points of
`standardIntegralModel` and satisfies `WeakExpansion.IsSpecialVertexCompact`,
together with discrete-series orbit finiteness for \(\mathrm{GL}_n\) and
`RationalSourceFourierData.PlancherelStatement` on these data: bijectivity of
the invariant synthesis, the pairing identity, the inverse identity, Fourier
inversion, character inversion, orbit finiteness on every semistandard Levi
and finiteness of the compact-fixed spectral index set
(`rationalSemistandardThetaFixed`) for every compact open subgroup.
`generalLinearSourcePlancherelRealizationReduction` in
`GeneralLinearSourcePlancherelRealizationProof` derives it from
`GeneralLinearSourcePlancherelStatement` and
`RationalDiscreteSeriesOrbitFinitenessStatement`.

## Assembly

`RationalSourcePlancherelStatement` (module `RationalSourcePlancherelAssembly`)
is the conjunction of `RationalSourceSynthesisIsometryStatement`,
`RationalSourceSynthesisInverseStatement`,
`RationalSourceSynthesisSurjectivityStatement`,
`RationalSourceCharacterInversionStatement`,
`RationalFixedCoefficientFinitenessStatement`,
`RationalDiscreteSeriesOrbitFinitenessStatement`,
`GeneralLinearSourcePlancherelStatement` and
`GeneralLinearSourcePlancherelRealizationStatement`.
`RationalSourcePlancherelReductionStatement` derives it from the VI.3.1
continuity statement and the VII.2.5 inverse statement.

`rationalSourcePlancherelReduction` in `RationalSourcePlancherelAssemblyProof`
proves this reduction. With the two premises and
`rationalSourceProperPacketIntegrability` and
`rationalSourceProperOrbitSymmetry` it forms
`RationalSourceSynthesisInputsStatement`, and with the three transport proofs
`RationalSourceAssociationTransportStatement`. The isometry, surjectivity and
character inversion reductions give the next three conjuncts. Fixed-coefficient
finiteness comes from `rationalCuspidalCompactIwasawaFinitenessReduction`
applied to `rationalIwasawaCompactExistence`, to
`rationalSourceDegreeZeroCentralFiniteReduction` of the degree-zero operator
part of `rationalSourceSynthesisReduction`, and to
`rationalCuspidalFixedCoefficientLifting`; orbit finiteness then follows by
`RationalFixedCoefficientFinitenessStatement.orbitFiniteness`. The two
general linear reductions give the last two conjuncts, so the
\(\mathrm{GL}_n\) realization holds under the same two premises as the
general framework. Applied to `rationalSourceComponentContinuity` and
`rationalSourceSynthesisInverse`, the reduction proves
`RationalSourcePlancherelStatement` with no hypotheses. This is
`rationalSourcePlancherel` in `RationalSourcePlancherelProof`, which uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

The first six conjuncts are the general framework results. They hold for
every connected reductive group over a nonarchimedean local field and every
choice of source data, under the premises displayed in each statement. Some
of these premises follow in general from proved Library theorems. Spectral
fiber finiteness is `Langlands.GroupScheme.semistandardSpectralFiberFiniteness`.
Schwartz membership of the weighted synthesis follows from the VI.3.1
continuity `rationalSourceComponentContinuity` by
`GlobalSynthesis.schwartzMembership_of_componentContinuity`. The tempered
coefficient premise of character inversion follows from
`SpecialCompactProperties`, the Iwasawa pair and the closed embedding by
`RationalSemistandard.temperedInductionAt`. The premises on the compact are
hypotheses of the general conjuncts: `IsSourceCompactAt`,
`SpecialCompactProperties`, `WeakExpansion.IsSpecialVertexCompact` and the
Iwasawa pair. So is the \(L^2\) weight condition of Lemma II.1.5 (p. 252).
`rationalXiSquareIntegrable_of_upperBound`, applied to `rationalXiUpperBound`,
derives it from two external structural inputs at one compact open subgroup:
Renard's simultaneous standard basis (V.5.2) and the covering clause of the
Cartan decomposition (V.5.1 (4)). The seventh conjunct,
`GeneralLinearSourcePlancherelStatement`, is the \(\mathrm{GL}_n\) instance at
the integral points of `standardIntegralModel`, where
`generalLinearPacketCompact` and `generalLinearIntegralCompact` discharge the
compact premises. `generalLinearPacketCompact` also supplies the basis and
the covering, hence the \(L^2\) weight condition. The eighth,
`GeneralLinearSourcePlancherelRealizationStatement`, also asserts that the
source data exist. It is the unconditional \(\mathrm{GL}_n\) theorem.

## Dependency closure and reuse audit

The theorem `rationalSourcePlancherel` keeps both universe parameters, `u`
for the field and `uV` for the representation carriers. Its dependency
closure was computed in Lean at Library commit
`8cb6e28d2428ddb8de722ccfdd0a722afe382381`, starting from the theorem itself.
The traversal followed the constants in the type and the value of every
declaration reached, and the constructors of every inductive type. The
closure has 268,665 declarations. Of these, 127,677 are Library declarations
from 10,031 modules, and the rest come from Mathlib, Batteries and the Lean
core. The theorem has no hypotheses and uses
only the three standard axioms. Every proposition its proof uses as a
premise is therefore discharged by a proof inside the closure. A
statement-only proposition appears there only as a definition, never as an
assumption.

The four reused areas below name declarations that are in this closure.
Names without a namespace are relative to `Langlands.HarishChandraSchwartz`.

| Area | Earlier Library and Mathlib declarations | Adapters at the source compact |
| --- | --- | --- |
| Haar measures and moduli | Mathlib's `MeasureTheory.Measure.IsHaarMeasure`, `MeasureTheory.Measure.modularCharacter` and `MeasureTheory.mulEquivHaarChar`; `Langlands.HaarModulus.closedRestrictCharacter`, the modulus of conjugation on a closed subgroup restricted to a subgroup normalizing it, used as \(\delta_U\); `Langlands.Haar.subgroupCompactOpenHaar` and `Langlands.Haar.compactOpenHaarAlong`, Haar measures on a subgroup giving mass one to the inverse image of a common ambient compact open. | `Langlands.Plancherel.RationalDynamicSource.ambientHaar`, `RationalSemistandard.LeviModel.sourceQuotientHaar` and `RationalSemistandard.LeviModel.sourceQuotientHaar_isInvInvariant`. `rationalMinimalModulus_eq_modularCharacter` and `modularCharacter_standardParabolicPoints` identify the radical moduli with Mathlib's modular character. They use `Langlands.Aubert.General.RationalPointFamily.RationalParabolicModulusStatement`, which `Langlands.Aubert.General.RationalPointFamily.rationalParabolicModulus_of_reductiveUnimodularity` proves. |
| Schwartz–Bruhat test functions | `Langlands.HarmonicAnalysis.SchwartzBruhat`, the locally constant compactly supported functions, and its operations in the namespace `Langlands.Hecke.TestFunction` (characteristic functions, subgroup indicators, convolution, bi-invariant parts). They enter through `Langlands.Hecke.HeckeAlgebra.toTestFunction` and the compact averages `Langlands.BruhatTits.SpecialCompact.averageTestFunctional` of Jacquet modules. | The Schwartz space of the theorem is `RationalSchwartzSpace` (module `RationalWeights`), defined by the weights `rationalXi` and `rationalHeight`. The embedding `rationalSchwartzOfTestFunction` of test functions into it is not in the closure. |
| Square-integrable and tempered coefficients | `Langlands.Plancherel.IsSquareIntegrableModCentralSubgroup`, `Langlands.IsSquareIntegrableModCenter`, `HasTemperedCoefficients` and `SquareIntegrableWeight`. | `RationalSemistandard.orbitRepresentative_isSquareIntegrable`, `isUnitarizable_of_isSquareIntegrableModCentralSubgroup`, `hasXiBoundedCoefficients_of_rationalSquareIntegrable`, `rationalXiSquareIntegrable_of_upperBound` with `rationalXiUpperBound`, `hasTemperedCoefficients_normalizedInduction_of_tempered`, and `RationalSemistandard.temperedInductionAt`. |
| Jacquet exponents | In the namespace `Langlands.Aubert.General.RepresentedParabolic`: `jacquetFunctor`, `IsNormalizedJacquetExponent`, `IsNormalizedExponentTempered` and `squareIntegrableNormalizedTempered`. The last proves that a representation square integrable modulo the center satisfies the normalized-exponent temperedness condition at every actual rational parabolic (Renard, VII.2.1, Remark 2). Also `Langlands.Aubert.General.RationalPointFamily.HasStrictNormalizedJacquetExponents`. | `RationalSemistandard.inducedJacquetTemperedExponentBound` treats the normalized inductions of the unitary unramified orbit of a representation square integrable modulo the split component. For a central element contracting the radical, every central exponent \(\chi\) of their Jacquet modules satisfies \(|\chi(z)|\le 1\), with a bound \(r<1\) uniform along the orbit whenever \(|\chi(z)|<1\). |
