# Fixed auxiliary tests at two split places with nonzero upper twisted factors

Module `Langlands.TraceFormula.CyclicScalarSplitAuxiliaryTests`, namespace
`Langlands.TraceFormula`. It proves `exists_matchedFiniteTests_insert_split`, and states
`CyclicScalarSplitAuxiliaryTestsStatement.{u, uW}` and proves it as
`cyclicScalarSplitAuxiliaryTests`. The statement has the propositions
`SplitTensorTwistedTraceStatement.{u, u}`,
`TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` and
`TwistedTraceRegularNonvanishingStatement.{u, u, u}` as hypotheses; this module proves none
of them.

## Setting

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ` and a length `l`, `n = r + 1`, `D : CyclicScalarCuspidalSpectra K L r σ` fixed scalar
cuspidal spectra for `GL_n` over `K` and its Weil restriction `W` from `L`, and
`C : CyclicScalarFactoredSpectra K L r σ mF mL D` factored spectra on them (module
`CyclicScalarFactoredSpectra`), for prescribed measures `mF`, `mL` at the infinite
places. Let `H : CyclicLocalHaarData K L n` be local Haar data, `s` a finite set of finite
places of `K`, and `v`, `v₁`, `v₂` places of `s` with `v₁ ≠ v` and `v₂ ≠ v`. For a finite
place `p` of `K`, `E_p = LocalBaseChangeAlgebra K L (.inr p)` is `K_p ⊗_K L` and
`localGalois K L σ (.inr p)` is `id ⊗ σ` on it. Local pairs `CyclicFiniteTestPair K L r σ l
H p` (a lower Schwartz–Bruhat function on `GL_n(K_p)`, upper ones on `GL_n(L_q)` for the
places `q` above `p`, and the concordance for `H` of the lower function with the product
test `finiteWeilProductTest K L n p` of the upper ones) and families of matched finite
tests `CyclicMatchedFiniteTests K L r σ l H s` are those of the module
`MatchedFiniteTestInsertion`.

## Assembly with two auxiliary places

`exists_matchedFiniteTests_insert_split` takes a place `q` of `L` above `v₁`, local pairs
`F p` at the places `p ≠ v` of `s`, and a local pair `B` at `v`, and assumes

- the lower test of `F v₁` and its upper test at `q` have vanishing constant terms
  (`HasVanishingConstantTerms`);
- the lower test of `F v₂` has regular elliptic support (`IsEllipticSupported`) and the
  product of its upper tests has `id ⊗ σ`-elliptic support (`IsSigmaEllipticSupported`
  for `l`).

It gives `P : CyclicMatchedFiniteTests K L r σ l H s` whose elliptic place is `v₂`, whose
lower cuspidal place is `v₁` and whose upper cuspidal place is the place of the level of
`L` given by `q` (`finitePreimagePlace K L s v₁ q`), with local pair `B` at `v` and local
pair `F p` at every other place `p`. No condition is put on `B`. It is
`exists_matchedFiniteTests_of_localPairs` applied to the family equal to `B` at `v` and to
`F` elsewhere.

## The choice of the fixed pairs

`CyclicScalarSplitAuxiliaryTestsStatement` concerns a twist-fixed upper summand `Q` of `D`
(one with `D.perm Q = Q`), with its trace factors `C.upper Q` and twist factors
`C.twist Q`; a cuspidal operator realization `U` over `L` with a spectral presentation
`P : CuspidalSpectralPresentation.{u, uW} U`; and a linear map `Φ` from the space of `U` to
the full cuspidal space of `W`. The adelic quotient of `L` is assumed compact (an instance
hypothesis). Its premises are:

1. `SplitTensorTwistedTraceStatement.{u, u}`,
   `TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u}` and
   `TwistedTraceRegularNonvanishingStatement.{u, u, u}`;
2. `IsCyclicAlgebra σ l`;
3. the matching measures are the normalized ones: at every finite place `p`,
   `H.base (.inr p) = finiteIntegralHaar K n p` and
   `H.upper (.inr p) = finiteWeilProductHaar K L n p`;
4. `Φ` is the quotient class map of the realization (`IsWeilFormClass`), and its range lies
   in the summand `Q`;
5. the isomorphism class of `U` is `σ`-stable (`U.isoClass.IsGaloisStable σ`);
6. `v₁ ≠ v₂`, and both places are cyclically split: `IsCyclicShiftSplit K L K_{vᵢ} σ l`,
   that is, a `K_{vᵢ}`-algebra isomorphism `K_{vᵢ} ⊗_K L ≃ K_{vᵢ}^l` carries `id ⊗ σ` to the
   cyclic shift of coordinates;
7. for every place `w` of `L` above `v₁`, and for every place `w` above `v₂`, the presented
   local component `P.localComponent w` is supercuspidal.

The conclusion is a place `q` of `L` above `v₁` and local pairs `F p`, one at every place
`p ≠ v` of `s` (concordant for the measures of `H`, as part of the structure of a local
pair), such that

- the lower test of `F v₁` and its upper test at `q` have vanishing constant terms;
- the lower test of `F v₂` has regular elliptic support and the product of its upper tests
  has `id ⊗ σ`-elliptic support;
- at every place `p ≠ v` of `s`, the twisted trace of the local factor `(C.upper Q).ρ p`
  against the twist factor `(C.twist Q).A p`, for `weilSpectralFiniteHaar K L n p`, on the
  pullback `weilSpectralFiniteTest K L r p` to the scheme local points of the product of
  the upper tests of `F p`, is nonzero.

These are exactly the hypotheses of `exists_matchedFiniteTests_insert_split`, so the pairs
`F` can be completed by any pair at `v` to a family of matched finite tests.

## Proof

At `v₁` and at `v₂` the theorem `splitPlaceCyclicTestPairs` (module
`SplitPlaceCyclicTestPairs`), with premises 1–3, 5–7, gives a cusp-form pair `B₁` at `v₁`
(with its place `q`) and, using the elliptic nonvanishing premise, an elliptic pair `B₂` at
`v₂`. For each of them the twisted trace of the tensor product `τ_{vᵢ}` of the presented
components above `vᵢ` (`tensorPullbackRepresentation`) on the product test does not vanish,
for every admissibility proof and every `id ⊗ σ`-intertwiner. The theorem
`cyclicScalarUpperGroupedPresentationFactor` (module
`CyclicScalarUpperGroupedPresentationFactor`), with premise 4 and the irreducibility and
admissibility contained in premise 7, gives an admissibility proof of `τ_{vᵢ}` and an
intertwiner whose twisted trace equals that of `(C.upper Q).ρ vᵢ` against
`(C.twist Q).A vᵢ` on the pulled-back test; hence the latter is nonzero on the tests of
`B₁` and `B₂`. At every other place `p ≠ v` of `s`,
`exists_cyclicScalarUpperRegularFiniteTest` (module `CyclicScalarPresentationFactors`),
with the regular nonvanishing premise, gives a regular concordant pair for the normalized
measures with nonzero twisted factor; premise 3 makes it concordant for `H`. The family
`F` is `B₁` at `v₁`, `B₂` at `v₂` and these regular pairs elsewhere.

## Origin

The statement is internal to the Library's models. It fixes the auxiliary local test
functions of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1, §6.3, proof of Theorem 6.2 (printed pp. 54–57), in the
case where the two auxiliary places split completely in `L`: a pair of matching functions
with cusp-form behaviour at one auxiliary place and one with elliptic support at another,
together with matching functions at the remaining places of the finite set, chosen so that
every local twisted trace of the given `σ`-stable representation away from the
distinguished place `v` is nonzero. The test at `v` can then vary while the other factors
stay fixed. The module `CyclicScalarAuxiliaryTests` treats the case of an auxiliary place
with a single place above it.
