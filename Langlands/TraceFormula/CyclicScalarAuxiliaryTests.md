# Fixed auxiliary tests with nonzero upper twisted factors

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ` and a length `l`, `D` fixed scalar cuspidal spectra for `GL_{r+1}` over `K` and its
Weil restriction `W` from `L`, and `C` factored spectra on them (module
`CyclicScalarFactoredSpectra`). Let `H : CyclicLocalHaarData K L (r+1)` be local Haar
data, `s` a finite set of finite places of `K`, and `v`, `aux` two places of `s`. Local
pairs `CyclicFiniteTestPair` (a lower test at a place and upper tests at the places
above it, with concordant product) and their assembly are those of the module
`MatchedFiniteTestInsertion`.

## The choice of the fixed pairs

`CyclicScalarAuxiliaryTestsStatement` concerns

- a twist-fixed upper summand `Q` of `D` (one with `D.perm Q = Q`), with its trace
  factors `C.upper Q` and twist factors `C.twist Q`;
- two distinct places `v ≠ aux` of the level `s`, and a place `q` of `L` above `aux`;
- a cuspidal operator realization `U` over `L` with a spectral presentation `P`, and a
  linear map `Φ` from the space of `U` to the full cuspidal space of `W`. The adelic
  quotient of `L` is assumed compact (an instance hypothesis).

Its premises are:

- the two local propositions `TwistedSupercuspidalCuspFormMatchingStatement` and
  `TwistedTraceRegularNonvanishingStatement`;
- `IsCyclicAlgebra σ l`;
- the matching measures are the prescribed normalized ones: at every finite place `p`,
  `H.base p = finiteIntegralHaar K (r+1) p` and
  `H.upper p = finiteWeilProductHaar K L (r+1) p`;
- `Φ` is the quotient class map of the realization (`IsWeilFormClass`): it sends each
  form to the class of its continuous function, and its range lies in the summand `Q`;
- `q` is the only place of `L` above `aux`;
- the presented local component `P.localComponent q` is supercuspidal.

The conclusion is a family of local pairs `F p`, one at every place `p ≠ v` of the
level `s`, concordant for the measures of `H` (this is part of the structure of a local
pair), such that

- at `aux`, the lower test `(F aux).lower` and the upper test `(F aux).upper q` have
  vanishing constant terms (`HasVanishingConstantTerms`);
- at every place `p ≠ v` of `s`, the twisted trace of the local factor `(C.upper Q).ρ p`
  against the supplied twist factor `(C.twist Q).A p`, on the product of the upper
  tests of `F p` read on the scheme local points, for `weilSpectralFiniteHaar`, is
  nonzero.

The theorem `cyclicScalarAuxiliaryTests` proves it. At `aux`, where there is one place
above, `cyclicScalarUpperPresentationFactor` transports the selected local intertwiner
to the presented supercuspidal component pulled back to `GL_{r+1}(K_aux ⊗_K L)`, and
`auxiliaryCuspFormTensor`, which uses the cusp-form matching premise and the positive
rank, gives a concordant pair with both constant-term conditions and nonzero twisted
trace. At the other places of `s`
different from `v`, `exists_cyclicScalarUpperRegularFiniteTest` gives a concordant pair
with nonzero twisted factor whose upper test is a product of tests at the completions
above the place; it uses the regular nonvanishing premise. The equalities of `H` with
the normalized measures make these pairs concordant for `H`.

## Assembly with a variable elliptic pair

`exists_matchedFiniteTests_insert_elliptic` takes local pairs `F p` at the places
`p ≠ v` of `s`, a place `q` above `aux ≠ v`, and a local pair `B` at `v`, and assumes

- `(F aux).lower` and `(F aux).upper q` have vanishing constant terms;
- the lower test of `B` has regular elliptic support (`IsEllipticSupported`) and the
  product of the upper tests of `B` has `σ`-elliptic support
  (`IsSigmaEllipticSupported`).

It gives a family `P : CyclicMatchedFiniteTests K L r σ l H s` whose elliptic place is
`v`, whose lower cuspidal place is `aux` and whose upper cuspidal place is `q`, with
local pair `B` at `v` and local pair `F p` at every other place. Thus the insertion
keeps all the other local pairs, including both vanishing constant-term conditions at
`aux` and `q`. It is `exists_matchedFiniteTests_of_localPairs` applied to the combined
family.

The purpose of the two results is to fix the detecting factors away from `v` before
the test at `v` varies: the cusp conditions at the auxiliary place and the elliptic
support at the distinguished place are imposed separately, and here the auxiliary
place has a single place above it.
