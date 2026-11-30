# Hecke-weighted expansions on the split centre from a choice of auxiliary tests

Module `Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoice`,
namespace `Langlands.TraceFormula`.

`CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement` (module
`Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentre`) asks for a
Hecke-weighted comparison `HasCuspidalHeckeTraceComparison` at a finite place `v` of `F` with
exactly one place `w` of `E` above it. It is stated for upper cusps trivial on the split centre
and cyclic degree `l ≥ 2`. This module reduces that statement to four inputs:

* the global matching statement `GeneralLinearBaseChangeGlobalMatchingStatement`;
* the fundamental lemma `FundamentalLemmaStatement`;
* the recovery of cuspidal Euler constituents `CuspidalEulerConstituentRecoveryStatement`;
* a choice of tests at the places other than `v`, stated as
  `CyclicSplitPlaceRegularPairTestChoiceStatement` below.

The module does not prove any of the four. Each is a hypothesis of the reduction statement.

## Definitions

* `CyclicSplitPlaceRegularPairTestChoiceStatement.{u, uW}` assumes the hypotheses of
  `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement` that come before its conclusion,
  except the irreducibility and admissibility of the component at `w`. Precisely:
  * `F`, `E` are number fields in one universe `u`, and `E/F` is finite-dimensional;
  * the adele quotients of `F` and `E` are compact;
  * `σ` is an `F`-automorphism of `E` with `IsCyclicAlgebra σ l` and `2 ≤ l`;
  * every infinite place of `F` is split (`IsCyclicShiftSplit`);
  * `w` is the only place of `E` above the finite place `v`;
  * `v₁ ≠ v₂` are finite places of `F` that are split (`IsCyclicShiftSplit`);
  * `T` is a cuspidal operator realization of `GL_{r+1}` over `E` with a spectral presentation
    `P` in universe `uW`;
  * `T` has a unitary central character, is trivial on the split centre
    (`CuspidalPairPoles.IsTrivialOnSplitCentre`) and has a `σ`-stable class;
  * the components of `P` at all places above `v₁` and above `v₂` are supercuspidal.

  Under these hypotheses it asserts `CyclicScalarPlaceTestChoice F E r σ l v T` (module
  `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge`). The family of tests
  at `v` is the type `RegularNormConcordantPair` of regularly supported concordant pairs whose
  lower test has determinants in the norm group. It is formed for `localGalois F E σ (.inr v)`,
  `l` and the normalized finite Haar measures `finiteIntegralHaar F (r + 1) v` and
  `finiteWeilProductHaar F E (r + 1) v`. Lower tests are the second components and upper tests
  the first components.

  Unfolded, the statement says the following. Take any archimedean measures `mF`, `mL`,
  cuspidal spectra `D`, factored spectra `C`, `σ`-fixed twisted summand `Q`, and complex linear
  map `Φ` from the space of `T` to the cuspidal spectrum of `E`. Assume that every value of `Φ`
  is a Weil form of the class of `T` (`IsWeilFormClass`) and that the range of `Φ` lies in `Q`.
  Then there is a finite set `s₁` of finite places of `F` such that the following holds for every
  finite set `s` of finite places that contains `v` and `s₁`. For all local Haar data `H` whose
  measures at every finite place `p` are `finiteIntegralHaar F (r + 1) p` and
  `finiteWeilProductHaar F E (r + 1) p`, there is one family `F p` of test pairs, indexed by
  the places `p ≠ v` of `s`, such that:
  * every pair `x` of the family is the local pair at `v` of some matched finite tests `P` at
    `s` whose lower test at `v` is `x.val.2`, whose upper test at `v` (after
    `finiteWeilProductTest`) is `x.val.1`, and whose local pair at every other place `p` of `s`
    is `F p`; the family `F` is the same for all `x`;
  * at every place `p ≠ v` of `s`, the twisted trace of the upper factor of `Q` against the
    twist of `Q` is nonzero at the upper test of `F p` (read through
    `weilSpectralFiniteTest`).

  Matched finite tests at `s` are the structure `CyclicMatchedFiniteTests` (module
  `Langlands.TraceFormula.UniformMatchedSmoothingAcrossLevels`). It consists of a lower test at
  every place of `s` and an upper test at every place of `E` above `s`, concordant place by place
  for the given Haar data, together with three designated places:
  * a place of `s` at which the lower test has vanishing constant terms
    (`HasVanishingConstantTerms`);
  * a place of `E` above `s` at which the upper test has vanishing constant terms;
  * a common place of `s` at which the lower test is supported in the regular elliptic set
    (`IsEllipticSupported`) and the grouped upper test formed from the upper tests above it
    (`finiteWeilLocalTensorTest`) is supported in the `σ`-elliptic set
    (`IsSigmaEllipticSupported`).

  The statement does not say which places these are. They are part of the matched tests `P`
  chosen for each `x`.

* `CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement.{u, uV, uW}` is the
  implication

  `GeneralLinearBaseChangeGlobalMatchingStatement.{u}` →
  `FundamentalLemmaStatement.{u, u}` →
  `CuspidalEulerConstituentRecoveryStatement.{u, u}` →
  `CyclicSplitPlaceRegularPairTestChoiceStatement.{u, uW}` →
  `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement.{u, uV, uW}`.

## Result

`cyclicStableCuspidalHeckeExpansionOnSplitCentre_of_testChoice` proves
`CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement.{u, uV, uW}`.

## Proof

1. From the hypotheses of `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`, the proof
   derives:
   * `FiniteDimensional F E`, by `Module.Finite.of_restrictScalars_finite` over `ℚ`;
   * `IsUnramifiedAtInfinitePlaces F E`, from the splitting at the infinite places by
     `cyclicShiftSplitUnramifiedAtInfinity`;
   * `CuspidalEulerConstituentRecoveryAt E`, from the recovery statement by
     `HeckeIsolation.recoveryAt_of_statement`.
2. The test choice hypothesis, applied to the same data, gives `CyclicScalarPlaceTestChoice`
   for the regularly supported concordant pairs at `v`.
3. `cyclicScalarSphericalTraceComparisonDischarge` (universes `u, uV, uW, u`) then gives
   `CyclicScalarSphericalTraceComparisonAt`. This is an admissibility proof `hτ` for the
   component `τ` of `P` at `w`, read as a representation of `GL_{r+1}` of
   `LocalBaseChangeAlgebra F E (.inr v)` through `uniqueFiniteLocalMatrixEquiv`, and a
   `σ`-intertwiner `B`. With them `HasCuspidalSphericalTraceComparison` holds for the lower
   tests `x.val.2` and the twisted traces of `τ` against `B` at `x.val.1`.
4. `HasCuspidalSphericalTraceComparison.to_heckeComparison` turns this into
   `HasCuspidalHeckeTraceComparison` for the same tests.
5. `heckeExpansionConclusion_of_uniquePlace` rewrites the comparison in the coordinates of
   `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`. There the representation is
   `PiV`, the tensor algebra is `v.adicCompletion F ⊗[F] E` and the measures are Haar measures.
   The proof keeps the same admissibility proof, intertwiner and Haar measures.

The module adds private local instances for the topology of `GL_{r+1}(F_v)` (Hausdorff,
locally compact, totally disconnected), for the Borel structures on general linear groups, and
for the algebra, finiteness and module topology of `LocalBaseChangeAlgebra F E (.inr v)` over
`F_v`. `HasCuspidalSphericalTraceComparison.to_heckeComparison` needs them.

## Origin

The source is Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1.

* The simple trace formulas of Lemmas 2.4 and 2.5 (printed pp. 13–15) use two split places.
  At the first, the test is a coefficient of a supercuspidal representation. At the second, it
  is supported on regular elliptic elements.
* In Section 6.3(a), Lemma 6.5 (printed pp. 54–55), a discrete series representation of the
  group over the base field is globalized.
* In Section 6.3(b) (printed pp. 56–57), Arthur and Clozel start with a `σ`-discrete local
  representation `Π₀` of the group over the extension. A twisted pseudo-coefficient and a
  nonzero global twisted trace give a cuspidal representation `Π` over the extension. Its factor
  at the first split place `v₁` is a tensor power of a supercuspidal representation, its factor
  at the second split place `v₂` is a tensor power (because it is `σ`-stable), and its factor at
  an auxiliary inert place `v₃` is Steinberg. Comparing traces yields the global identity (6.5)
  (printed p. 57). Only after (6.5) do they identify the representations of the group over the
  base field on its right-hand side, by Chapter III, Theorem 3.1.

This module is an assembly step informed by that global identity and by the variation of
spherical factors in Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle* (2011), II.6.6 and II.6.10, identities (1)–(3). It is not a step of
either source. In the Library's setup the representation is supercuspidal above both split
places `v₁` and `v₂`; these are hypotheses of
`CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`, and
`CyclicSplitPlaceRegularPairTestChoiceStatement` carries them. The test-choice statement asks
for one pair at every place of the level other than `v`. It leaves unspecified which places
carry the cuspidal conditions and the common elliptic condition of the matched finite tests.
Stating the choice of auxiliary tests as one separate hypothesis, and isolating the place `v`
through the Hecke-weighted comparison, are specific to the Library's formulation.
