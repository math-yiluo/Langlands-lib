# The global cuspidal cyclic lift of any degree (proof)

Module `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof`, namespace
`Langlands.TraceFormula`. The theorem

```lean
theorem cuspidalCyclicBaseChangeLiftAnyDegree :
    CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{u, uV, uW}
```

proves the proposition of module
`Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement` at all of its
universe parameters, with no hypotheses.

## The statement

Let `L/K` be a cyclic extension of number fields of degree `l` with generator `σ`, split at
every infinite place with cyclic shift action, and with compact adele quotients. Let `S` be a
cuspidal operator realization of `GL_{r+1}` over `K` with unitary central character and `D` a
spectral presentation of `S` with irreducible admissible components at every finite place,
supercuspidal at two distinct finite places `v₁, v₂` that split with cyclic shift action. Then
there are a cuspidal operator realization `T` of `GL_{r+1}` over `L` and a spectral
presentation `P` of `T` such that

1. `T` has unitary central character;
2. `P.spectralSystem` is an arithmetic weak base change of `D.spectralSystem`;
3. at every finite place `v` outside the exceptional set of `D` all of whose places `w` above
   are unramified, every such `w` is outside the exceptional set of `P` and the Satake
   parameters of `P` at `w` are those of `D` at `v` raised to the residue degree of `w`;
4. for every finite place `v` that splits with cyclic shift action and every place `w` above
   `v`, the component of `P` at `w`, pulled back along `K_v → L_w`, is isomorphic to the
   component of `D` at `v`;
5. at every finite place `v` with a single place `w` above it, put `E_v = K_v ⊗_K L` (with its
   module topology over `K_v`) and `σ_v = id ⊗ σ`. The component `π_v` of `D` at `v` and the
   component of `P` at `w` pulled back to `GL_{r+1}(E_v)`, written `Π_v`, are admissible and
   satisfy `IsSigmaLift σ_v l π_v _ Π_v _ A c` for a σ_v-intertwiner `A` and a constant `c`:
   `c ≠ 0`, and for all Haar measures on `GL_{r+1}(K_v)` and `GL_{r+1}(E_v)` and every pair
   `(φ, f)` of Schwartz–Bruhat functions concordant for them, `tr (Π_v(φ) ∘ A) = c · tr π_v(f)`;
6. the components of `P` are irreducible admissible at every finite place.

This is cyclic base change of Arthur–Clozel 1989, Chapter 1, §6.3 (printed pp. 54–57) and
Chapter III, Theorem 3.1 (printed p. 201) for cuspidal representations with two split
supercuspidal components; the local identity at the places with a single place above is that
of Henniart–Lemaire 2011, II.6.13 (printed pp. 129–130).

## The global comparison

The global input is the theorem `cuspidalCyclicBaseChangeRegularLiftAnyDegree` (module
`Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegree`), which proves
`CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW}`. That proposition has the
same hypotheses and the same clauses 1–4 and 6. Its clause 5 is the regular σ-lift identity
`IsRegularSigmaLift`: one nonzero constant `c` and one intertwiner `A` serve for all Haar
measures, and `tr (Π_v(φ) ∘ A) = c · tr π_v(f)` holds for the concordant pairs with `φ`
supported in the σ_v-regular set, `f` supported in the regular semisimple set and
`det g ∈ N_{E_v/K_v}(E_vˣ)` wherever `f(g) ≠ 0`.

That theorem is the comparison of the cuspidal spectral sides of the twisted trace formula over
`L` and the ordinary trace formula over `K` (`cuspidalCyclicLiftSpectralComparison`), with
ordinary traces at the finite places that split with cyclic shift action and twisted traces at
the finite places with a single place above. The lift exists because the character of the
supercuspidal component at `v₁` is not zero; proportional characters give the isomorphisms at
the split places; and at a place with a single place above, the nonvanishing of ordinary traces
on regularly supported norm tests (`Langlands.BaseChange.regularNormTraceNonvanishing`;
Harish-Chandra 1999, Theorem 16.3; Henniart–Lemaire 2011, II.6.7) makes the coefficient of the
twisted trace nonzero, so the identity holds with the quotient `c` of the two coefficients. The
page of `Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegree` describes this
argument.

## The passage to all concordant tests

The theorem `cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift` takes the global regular
lift `hG`, the local upgrade `hU : RegularSigmaLiftUpgradeStatement.{u, u, u, u}`, the integral
comparison `hInt : ConcordantIntegrableIntegralEqualityStatement.{u, u}` and the local
integrability of twisted characters `hTw : TwistedCharacterLocalIntegrabilityStatement.{u, u, u}`.
It applies `hG` and keeps `T`, `P` and clauses 1–4 and 6. At a finite place `v` with a single
place `w` above it, `hG` supplies the admissibility proofs `hπ` and `hP`, the intertwiner `A`
and the constant `c` with `IsRegularSigmaLift σ_v l π_v hπ Π_v hP A c`; the same witnesses
give clause 5. The theorem applies `hU` with `F = K_v`, with the valuative relation and local
field structure of `CompletionPadic.topologicalData v`, and with `E = K_v ⊗[K] L` in its module
topology. It supplies the following premises.

- `CharZero K_v` follows from the injectivity of `algebraMap K K_v`
  (`charZero_of_injective_algebraMap`).
- `cyclicAlgebraBaseChange` gives `IsCyclicAlgebra σ_v l` from `IsCyclicAlgebra σ l`.
- Both regular-value statements are `twistedCharacterRegularValues`. Regular transfer is
  `regularTransfer`, and the openness of the σ-regular set is
  `SigmaLiftCharacterIdentity.sigmaRegularOpen_of_cyclicNormLemma cyclicNormLemma`. The
  integral comparison is `hInt` for integrable functions and
  `concordantIntegralEquality_of_integrable hInt` for test functions. The integrability of
  ordinary and twisted characters is `characterLocalIntegrability_of_twisted hTw` and `hTw`.
- The hypothesis on `D` gives the irreducibility of `π_v`. Clause 6 gives the irreducibility
  of the component of `P` at `w`. The ring isomorphism `tensorUniqueCompletion v w hw` is the
  projection `E_v → L_w`; applying its inverse entrywise lifts every element of
  `GL_{r+1}(L_w)` to `GL_{r+1}(E_v)` (the private lemma
  `generalLinear_map_tensorPlaceAboveHom_surjective`). The pullback `Π_v` is therefore
  irreducible by `CuspidalSupport.isIrreducible_comp_iff`.

The representation spaces are the local realization spaces, submodules of the automorphic
forms over `K` and over `L`, which lie in `Type u`; so the upgrade is used at `{u, u, u, u}`
whatever the universes `uV` and `uW` of the presentations. The proof of this theorem sets
`maxHeartbeats` to `400000`.

The theorem `cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift_of_twistedIntegrability`
supplies `hU` as `regularSigmaLiftUpgrade` and `hInt` as
`concordantIntegralComparisonReduction ordinaryWeylHaarLocalPushforwards
twistedWeylHaarLocalPushforwards regularSemisimpleOpenConull sigmaRegularOpenConull`.
`regularSigmaLiftUpgrade` (module `Langlands.BaseChange.RegularSigmaLiftUpgradeProof`) works in
two steps. From the regular identity it derives the Shintani identity `IsShintaniLift`, the
pointwise comparison of the twisted character of `Π_v` with `c` times the character of `π_v`
(`SigmaLiftCharacterIdentity.isShintaniLift_of_isRegularSigmaLift`); the transferred ordinary
test is cut down to the norm determinants, which keeps concordance. From the Shintani identity
it recovers `IsSigmaLift` on all concordant tests by integrating the two locally integrable
characters (`sigmaLiftCharacterIdentityReverse`). The two Weyl integration formulas enter
through the integral comparison `hInt`. This is Henniart–Lemaire 2011, II.2.9 (printed
pp. 69–71), the equivalence of the σ-lift and the Shintani identity, and II.6.13 (printed
pp. 129–130), the σ-lift from the trace identity on regularly supported concordant pairs.

The theorem `cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLiftAnyDegree` supplies `hTw` as
`twistedCharacterLocalIntegrability` (Clozel 1987, Theorem 1; Arthur–Clozel 1989, Chapter 1,
Proposition 2.2) at `{u, u, u}`. Finally `cuspidalCyclicBaseChangeLiftAnyDegree` applies it to
`cuspidalCyclicBaseChangeRegularLiftAnyDegree.{u, uV, uW}`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

A traversal of the constants on which `cuspidalCyclicBaseChangeLiftAnyDegree` depends (types
and values, transitively) found 357,541 constants from 16,893 modules. None of them has a name
or module mentioning `DiscreteSeriesSigmaLift`, `LocalLanglands`, `AutomorphicInduction`,
`CyclicTransfer`, `SigmaLiftExistence`, `SigmaLiftConductor`, `SigmaLiftStructure`,
`LocalCyclicBaseChange` or `SigmaDiscreteDescent`. The only constants from
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement` are the definition
`IsRegularSigmaLift` and its auxiliary proofs. The constants from modules named after self-pairs
come from the global Rankin–Selberg theory (`Langlands.Global.RankinSelberg.SelfPair*` and
`Langlands.Global.Factors.CuspidalSelfPairContinuation*`), not from a local self-pair Euler
identity. The constants from `Langlands.Correspondence` are rank-one and unramified
constructions and supercuspidal twists used by that global theory.

All but 56 of these constants are already dependencies of
`cuspidalCyclicBaseChangeRegularLiftAnyDegree`; the 56 others come from this module, from the
statement module and from the local modules `Langlands.BaseChange.RegularSigmaLiftUpgradeProof`,
`Langlands.BaseChange.RegularSigmaLiftUpgradeStatement`,
`Langlands.BaseChange.SigmaLiftCharacterIdentityReverse`,
`Langlands.BaseChange.ConcordantIntegralEqualityStatement`,
`Langlands.BaseChange.TwistedCharacter` and the modules
`Langlands.BaseChange.SigmaLiftCharacterIdentity.{Forward, RegularForward, Reduction,
LocalValues, Localization, Parameters}`.

## References

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989, Chapter 1,
  §§2 and 6, and Chapter III, Theorem 3.1.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canadian Journal of
  Mathematics 39 (1987), §3.3, Theorem 1.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mémoires de la SMF 124, 2011, II.2.9, II.6.7 and II.6.13.
- Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, University
  Lecture Series 16, American Mathematical Society, 1999, Theorem 16.3.
