# Discharge of the spherical trace comparison at a place with one place above

Module `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge`, namespace
`Langlands.TraceFormula`.

`CyclicScalarSphericalTraceComparisonFamilyStatement` of
`Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonFamily` derives
`HasCuspidalSphericalTraceComparison` at a place `v` from ten premises about one level `s`. This
module derives those premises from:

* the global matching statement;
* the fundamental lemma;
* the recovery of cuspidal Euler constituents over `L`;
* the hypotheses on `L/K` and on the realization `U`;
* a choice of test pairs at the places of the level other than `v`.

Only the test choice depends on the family of tests at `v`. It is the hypothesis
`CyclicScalarPlaceTestChoice`.

## Setting

* `L/K` is a finite extension of number fields in one universe `u`, `n = r + 1`, `σ` is a
  `K`-automorphism of `L` and `l` is a natural number. The adele quotients of `K` and `L` are
  compact (instance arguments), except in `CyclicScalarPlaceTestChoice`, which does not use
  them.
* `v` is a finite place of `K` and `q` a place of `L` above `v` with `hq : ∀ q', q' = q`, so
  `q` is the only place above `v`.
* `U` is a cuspidal operator realization of `GL_n` over `L`, with a spectral presentation `Pu`
  in universe `uW`.
* `X` is a type in any universe `uX`. The map `lowerX` sends `X` to the Schwartz–Bruhat
  functions on `GL_n(K_v)`, and `upperX` sends it to the Schwartz–Bruhat functions on
  `GL_n(E_v)`. Here `E_v` is the completed tensor algebra `LocalBaseChangeAlgebra K L (.inr v)`.
* `τ` is the component of `Pu` at `q` viewed as a representation of `GL_n(E_v)`, that is
  `(Pu.localComponent q.1).representation.comp (uniqueFiniteLocalMatrixEquiv K L n v q hq).toMonoidHom`.

## Definitions

* `CyclicScalarLocalComponentIrreducibleAdmissible K L r x q U Pu` states that the component
  of `Pu` at `q` is irreducible and admissible.
* `CyclicScalarSphericalTraceComparisonAt.{u, uV, uW, uX} K L r σ x q hq U Pu lowerX upperX`
  states that there are:
  * an admissibility proof `hτ` of `τ`;
  * an intertwiner `B : SigmaIntertwiner (localGalois K L σ (.inr x)) n τ`;

  such that `HasCuspidalSphericalTraceComparison.{u, uV, uW, uX, u, u}` holds at `x`. The
  comparison is for `U`, `Pu`, the measure `finiteIntegralHaar K n x`, the lower tests
  `lowerX`, and the twisted traces `twistedDistribution (finiteWeilProductHaar K L n x) τ hτ B
  (upperX y)`. This is the conclusion of the family statement, with `τ` and `B` quantified.

  Both definitions take the place `x` as an explicit argument. In the proof the level is a
  finite set `s` and the place appears as `(⟨v, hv⟩ : s).1`, which is definitionally but not
  syntactically `v`. Its type of places above differs in the same way. As a definition applied
  to the place, the conclusion at `(⟨v, hv⟩ : s).1` is matched with the conclusion at `v`
  argument by argument, without unfolding the comparison.
* `CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX` is the choice of tests away from
  `v`. Consider any archimedean measures `mF`, `mL`, cuspidal spectra `D` and factored spectra
  `C`. Consider also a `σ`-fixed twisted summand `Q` and a linear map `Φ` from the space of `U`
  to the cuspidal spectrum of the Weil restriction. Assume the values of `Φ` are Weil forms of
  the class of `U` (`IsWeilFormClass`) and lie in `Q`. Then there is a finite set `s₁` of
  finite places with the following property. Let `s ⊇ s₁` be a finite set with `v ∈ s`, and
  let `H` be local Haar data whose finite measures are `finiteIntegralHaar` and
  `finiteWeilProductHaar`. Then there are test pairs `F p` (`CyclicFiniteTestPair`) at the
  places `p ≠ v` of `s` such that:
  * every `x : X` is the local pair at `v` of some matched finite tests `P` at `s`
    (`CyclicMatchedFiniteTests`). The lower test of `P` at `v` is `lowerX x`, the product
    (`finiteWeilProductTest`) of its upper tests at `v` is `upperX x`, and its local pairs at
    the other places of `s` are the `F p`;
  * at every place `p ≠ v` of `s`, the twisted trace of `Q` at the grouped upper test of
    `F p` is nonzero.

## Results

* `cyclicScalarSphericalTraceComparison_atLevel` gives the comparison at `v` from data at one
  level. The context is that of the family statement: factored spectra `C`, a matched
  archimedean convolution `A`, compactness proofs `hUF`, `hUE`, integrability proofs `hbF`,
  `hbE`, local Haar data `H`, a finite set `s`, a place `v : s`, pairs `F p` at the places of
  `s` other than `v`, and `c : ℝ`.
  * Hypotheses:
    * `FundamentalLemmaStatement`;
    * the recovery of cuspidal Euler constituents over `L`
      (`CuspidalEulerConstituentRecoveryAt L`);
    * `IsCyclicAlgebra σ l`;
    * the finite measures of `H` are `finiteIntegralHaar` and `finiteWeilProductHaar`;
    * the factored comparison with coefficient `c` at every level `t ⊇ s`: the lower and upper
      weights (`cyclicScalarLowerWeight`, `cyclicScalarUpperWeight`) of all matched finite
      tests at `t` have sums `y`, `y'` with `y' = c · y`;
    * every place of `L` above a place outside `s` has ramification index `1`;
    * a `σ`-fixed twisted summand `Qf` and a map `Φ` as in the test choice;
    * the exceptional set of the twist factors of `Qf` is contained in `s`;
    * the archimedean twisted trace of `Qf` for `A` is nonzero;
    * `CyclicScalarLocalComponentIrreducibleAdmissible` at `v`;
    * every `x : X` is the local pair at `v` of matched finite tests at `s` with local pairs
      `F p` off `v`, as in the test choice;
    * the twisted traces of `Qf` at the places `p ≠ v` of `s` on the grouped upper tests of
      `F p` are nonzero.
  * Conclusion: `CyclicScalarSphericalTraceComparisonAt` at `v`.
* `cyclicScalarSphericalTraceComparison_ofSpectra` gives the comparison for fixed `mF`, `mL`,
  `D`, `C` and a summand `Qf` with a map `Φ` as above.
  * Hypotheses:
    * `GeneralLinearBaseChangeGlobalMatchingStatement`, `FundamentalLemmaStatement` and the
      recovery of cuspidal Euler constituents over `L`;
    * `IsCyclicAlgebra σ l`, `2 ≤ l` and `IsUnramifiedAtInfinitePlaces K L`;
    * `CyclicScalarLocalComponentIrreducibleAdmissible` at `v`;
    * `CyclicScalarPlaceTestChoice`;
    * `mF` and `mL` are Haar measures.
  * Conclusion: `CyclicScalarSphericalTraceComparisonAt` at `v`.
* `CyclicScalarSphericalTraceComparisonDischargeStatement.{u, uV, uW, uX} K L r σ l v q hq U Pu
  lowerX upperX` is the main statement.
  * Hypotheses:
    * `GeneralLinearBaseChangeGlobalMatchingStatement`, `FundamentalLemmaStatement` and
      `CuspidalEulerConstituentRecoveryAt L`;
    * `IsCyclicAlgebra σ l`, `2 ≤ l` and `IsUnramifiedAtInfinitePlaces K L`;
    * the class of `U` is fixed by `σ` (`U.isoClass.IsGaloisStable σ`), and `U` is trivial on
      the split centre (`CuspidalPairPoles.IsTrivialOnSplitCentre U`);
    * the component of `Pu` at `q` is irreducible and admissible;
    * `CyclicScalarPlaceTestChoice K L r σ l v U lowerX upperX`.
  * Conclusion: `CyclicScalarSphericalTraceComparisonAt` at `v`.
  * It is proved by `cyclicScalarSphericalTraceComparisonDischarge`.

## Proof

`cyclicScalarSphericalTraceComparison_atLevel` applies
`cyclicScalarSphericalTraceComparisonFamily` and supplies its premises as follows.

* `cyclicScalarUpperPresentationFactor` gives the admissibility proof `hτ` and the intertwiner
  `B`. It also gives the equality of the twisted factor of `Qf` at `v` with the twisted trace of
  `τ` against `B`, which is premise 8. It uses `Φ`, the Weil form property, the inclusion of
  the range of `Φ` in `Qf`, and the irreducibility and admissibility of the component.
* At each place `p` outside `s` and each place `q'` above it, `unramifiedBaseChangeHom` gives a
  homomorphism `b` with `IsUnramifiedBaseChangeHom` for the inertia degree of `q'`. The
  ramification index of `q'` is `1` by hypothesis.
* `cyclicScalarSummandCharacterData` gives:
  * the characters `χU` and `χF` on the unit supports with their ratio, vanishing, bound and
    star clauses;
  * the presentations `S`, `Dp` of the lower unit-support summands with their clauses.
* `mem_cyclicScalarUpperUnitSupport` places `Qf` in the upper unit support `SU`, because its
  exceptional set is contained in `s`. This element is the summand `i₀`.
* `cyclicScalarUpperTwistedSummandUniqueness`, with the recovery hypothesis, shows that `i₀`
  is determined by its characters.
* `cyclicScalarUpperTwistedSatakeLabel` shows that, at all but finitely many places outside `s`,
  the characters of `i₀` are the Satake characters of the eigenvalues of `Pu`.
* `cyclicScalarUpperAwayWeight_ne_zero` gives premise 9 from the exceptional set, the
  archimedean nonvanishing and the local nonvanishing at the places of `s` other than `v`.
* `cyclicFiniteHaarNormalization_of_normalized` gives the volume normalization.

`cyclicScalarSphericalTraceComparison_ofSpectra` chooses the remaining data.

1. `exists_cyclicScalarUpperArchimedeanTraceDetection` gives a matched archimedean
   convolution `A` for which the archimedean twisted trace of `Qf` is nonzero.
2. The test choice gives the finite set `s₁`.
3. `eventually_ramificationIdx_eq_one` gives a finite set `R` of places of `K` outside which
   every place of `L` above has ramification index `1`.
4. `cyclicScalarFactoredSpectralComparison` is applied with the base level
   `s₁ ∪ {v} ∪ (C.twist Qf).exceptional ∪ R`. It uses the global matching statement and
   `generalLinearBaseChangeBasePlaceTraceComparison`. It gives the compactness and
   integrability proofs, a level `s` containing the base level, and local Haar data `H` with
   the normalized finite measures. It also gives the coefficient `c` and the comparison at
   every level `t ⊇ s`.
5. The test choice at `s` and `H` gives the pairs `F p`, the insertion of every member of the
   family, and the local nonvanishing.
6. `cyclicScalarSphericalTraceComparison_atLevel` at the place `⟨v, hv⟩` of `s` concludes.

`cyclicScalarSphericalTraceComparisonDischarge` chooses the spectral data and applies
`cyclicScalarSphericalTraceComparison_ofSpectra`:

* the cuspidal spectra `D` from `nonempty_cyclicScalarCuspidalSpectra`;
* `mF` and `mL` as the Haar measures `Measure.haar` at each archimedean place;
* the factored spectra `C` from `nonempty_cyclicScalarFactoredSpectra`, using
  `generalLinearIntegralFamilyTopology` and `groupSchemeCuspidalRestrictedTraceFactorization`;
* the `σ`-fixed summand `Qf` and the map `Φ` from `cyclicScalarStableSummandOfGaloisStable`,
  using the `σ`-stability of `U` and its triviality on the split centre. The range of `Φ` lies
  in `Qf` because its closure is `Qf`.

## Source

The argument is the localization step of Arthur–Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula* (1989), Chapter 1, §6.3, pp. 54–57. The tests at the
auxiliary places are fixed, and the spherical tests outside a finite set of places vary. The
comparison at `v` concluded here is derived by factorization from the global identity (6.5)
(printed p. 57), before the fibre is collapsed. The spherical variation used for the
separation is that of Henniart–Lemaire (2011), II.6.6 and II.6.10.
