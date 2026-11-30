# The spherical comparison producer on the split centre

Module `Langlands.TraceFormula.CyclicBaseChangeSplitCentreComparisonProducer`, namespace
`Langlands.TraceFormula`.

`CyclicBaseChangeSplitCentreComparisonProducerStatement`
(`Langlands/TraceFormula/CyclicBaseChangeEllipticTraceIdentityOfSplitCentreComparison.lean`)
is one of the three inputs from which
`cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison` derives the elliptic twisted
trace identity `CyclicBaseChangeEllipticTraceIdentityStatement`. It asks, for every datum of the
identity with both number fields in one universe and both cuspidal realizations trivial on
their positive split centres, for the spherical trace comparison
`CyclicBaseChangeSphericalComparisonAt hσ P w` at the base place `v`, for the elliptic norm
test pairs. This module proves it, at the index universes `uI = uJ = u`, from five named
premises. The module states each premise as a hypothesis and does not prove it.

## Setting and notation

For `cyclicScalarPlaceTestChoice_elliptic` the setting is that of
`Langlands.TraceFormula.CyclicScalarEllipticTestChoice`:

* `L/K` is a finite extension of number fields in one universe `u`, `n = r + 1`, `σ` is a
  `K`-automorphism of `L` and `l` is a natural number. The adele quotient of `L` is compact
  (instance argument).
* `F_v` is the completion of `K` at a finite place `v`, and `E_v` is the completed tensor
  algebra `LocalBaseChangeAlgebra K L (.inr v)`.
* `Xell` is the subtype of pairs `(φ, f)` of Schwartz–Bruhat functions on `GL_n(E_v)` and on
  `GL_n(F_v)` that satisfy `IsEllipticNormTestPair` for `localGalois K L σ (.inr v)`, `l`,
  `finiteIntegralHaar K n v` and `finiteWeilProductHaar K L n v`.

`CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX`
(`Langlands/TraceFormula/CyclicScalarSphericalTraceComparisonDischarge.lean`) is the choice of
test pairs at the places of a level other than `v`, for a family `(lowerX, upperX)` of tests at
`v`. It requires the following. Fix archimedean measures, cuspidal and factored spectra
`C`, a `σ`-fixed twisted summand `Q`, and a linear map `Φ` sending the space of `U` into `Q`,
whose values are Weil forms of the class of `U`. Then there is a finite set `s₁` of finite places
with the following property. For every finite `s ⊇ s₁` containing `v` and all local Haar data
normalized at the finite places, there are test pairs `F p` at the places `p ≠ v` of `s` such
that:

* every element `x` of the family is the local pair at `v`, with lower test `lowerX x` and
  product upper test `upperX x`, of matched finite tests at `s` whose pairs at the other places
  are the `F p`;
* the twisted trace of `Q` at each `F p` is nonzero.

## The elliptic family satisfies the test choice

`cyclicScalarPlaceTestChoice_elliptic` has the following hypotheses:

* `TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u}`
  (`Langlands/BaseChange/TwistedSupercuspidalCuspFormMatchingStatement.lean`), the matching of
  cusp forms at a place with a supercuspidal component;
* `TwistedTraceRegularNonvanishingStatement.{u, u, u}`
  (`Langlands/BaseChange/TwistedTraceRegularNonvanishingStatement.lean`), the nonvanishing of
  twisted traces on regular tests;
* `IsCyclicAlgebra σ l`;
* `v` is a finite place of `K` with exactly one place of `L` above it;
* `v' ≠ v` is a finite place of `K` with exactly one place `q` of `L` above it;
* `U` is a cuspidal operator realization of `GL_n` over `L` with a spectral presentation `P`
  (universe `uW`) whose component at `q` is supercuspidal.

The conclusion is `CyclicScalarPlaceTestChoice K L r σ l v U` for the family `Xell`, with
lower test `x ↦ x.val.2` (the function `f` on `GL_n(F_v)`) and upper test `x ↦ x.val.1` (the
function `φ` on `GL_n(E_v)`).

Proof. Take `s₁ = {v, v'}`. For `s ⊇ s₁`, the place `v'` lies in `s` and differs from `v`.
`cyclicScalarEllipticTestChoice` (`Langlands/TraceFormula/CyclicScalarEllipticTestChoice.lean`),
applied at the places `v` and `v'` of `s` with the given spectra, summand, map `Φ` and Haar data,
gives the test pairs and both required properties.

## The producer

`CyclicBaseChangeSplitCentreComparisonProducerOfPremisesStatement.{u, uV, uW}` is the
implication from the following premises to the producer statement, and
`cyclicBaseChangeSplitCentreComparisonProducer` proves it. The premises are:

* `GeneralLinearBaseChangeGlobalMatchingStatement.{u}`
  (`Langlands/TraceFormula/GeneralLinearBaseChangeGlobalMatchingStatement.lean`), the global
  matching statement;
* `FundamentalLemmaStatement.{u, u}` (`Langlands/BaseChange/FundamentalLemmaStatement.lean`);
* `CuspidalEulerConstituentRecoveryStatement` in the universes `(u, u)` and `(u, uW)`
  (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityStatement.lean`), the recovery of
  cuspidal Euler constituents;
* `TwistedSupercuspidalCuspFormMatchingStatement.{u, u, u}`;
* `TwistedTraceRegularNonvanishingStatement.{u, u, u}`.

The conclusion is `CyclicBaseChangeSplitCentreComparisonProducerStatement.{u, uV, uW, u, u}`.

Proof. Fix a datum: number fields `F`, `E` in the universe `u` with a generator `σ` of prime
degree `l`, places `v ≠ v'` of `F` with unique places `w`, `w'` above them, realizations `S`
and `T` with presentations `D` and `P`, `T` trivial on its split centre, supercuspidal components
of `P` at `w` and `w'`, and `T` a weak base change of `S`. The proof does not use the triviality
of `S` on its split centre or the hypotheses on `D`.

1. Supercuspidality of the component of `P` at `w` (`LocalRealization.IsSupercuspidal`) includes
   its irreducibility and admissibility.
2. `cyclicScalarPlaceTestChoice_elliptic`, applied to `E/F`, the place `v` and the cusp-form place
   `v'` with `w'`, gives the test choice for the elliptic norm test pairs at `v`.
3. `cuspidalWeakBaseChangeGaloisStability`
   (`Langlands/Automorphic/Unramified/CuspidalWeakBaseChangeGaloisStability.lean`), with the
   recovery statement in the universes `(u, uW)`, shows that the class of `T` is `σ`-stable.
4. `cyclicScalarSphericalTraceComparisonDischarge`
   (`Langlands/TraceFormula/CyclicScalarSphericalTraceComparisonDischarge.lean`) is applied with
   `K = F`, `L = E`, `U = T`, `Pu = P`, `q = w` and the elliptic family. Its premises are:
   * the global matching statement and the fundamental lemma;
   * the recovery statement at `E`, in the universes `(u, u)`;
   * `IsCyclicAlgebra σ l`, and `2 ≤ l` because `l` is prime;
   * the unramifiedness of `E/F` at the infinite places (an instance argument of the producer
     statement);
   * the `σ`-stability from step 3 and the triviality of `T` on its split centre;
   * the irreducibility and admissibility from step 1;
   * the test choice from step 2.

   It gives `CyclicScalarSphericalTraceComparisonAt` at `v`, for the measure
   `finiteIntegralHaar` and the twisted traces for `finiteWeilProductHaar`.
5. `cyclicBaseChangeSphericalComparisonAt_of_uniquePlace`
   (`Langlands/TraceFormula/CyclicScalarEllipticTestChoice.lean`) converts it into
   `CyclicBaseChangeSphericalComparisonAt hσ P w`. This is an implication, not a definitional
   identity: the source comparison is stated for the two fixed normalized measures, while the
   target comparison quantifies existentially over the admissibility proof, the intertwiner, the
   two Haar measures and their Haar proofs. The bridge keeps the admissibility proof and the
   intertwiner, and it supplies `finiteIntegralHaar` and `finiteWeilProductHaar` with their Haar
   proofs as the witnesses for the measures. Once these witnesses are chosen, the two comparison
   bodies agree definitionally.
