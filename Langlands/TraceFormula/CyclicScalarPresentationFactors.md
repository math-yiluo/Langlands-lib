# Trace factors in arithmetic cuspidal presentation coordinates

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ`, `G = GL_{r+1}` over `K` and `W` the Weil restriction of `GL_{r+1}` from `L` to `K`,
`D` fixed scalar cuspidal spectra and `C : CyclicScalarFactoredSpectra K L r σ mF mL D`
factored spectra on them (module `CyclicScalarFactoredSpectra`). The finite measures of
`C` are `baseSpectralFiniteHaar` and `weilSpectralFiniteHaar`: the pullbacks to the
scheme local points of the normalized matrix measures `finiteIntegralHaar K (r+1) v` on
`GL_{r+1}(K_v)` and `finiteWeilProductHaar K L (r+1) v` on `GL_{r+1}(K_v ⊗_K L)`.

## The lower factor

`CyclicScalarLowerPresentationFactorStatement` concerns a lower summand `Q` of `D`, a
cuspidal operator realization `R` over `K` with a spectral presentation `P`, a linear
map `Φ` from the space of `R` to the full cuspidal space of `G`, and a finite place `v`
of `K`. The adelic quotient of `K` is assumed compact (an instance hypothesis). The
premises are:

- `Φ` is the quotient class map: it sends each form of the realization to the class of
  its continuous function on the quotient (`IsGeneralLinearFormClass`);
- the range of `Φ` lies in the summand `Q`;
- the presented local component `P.localComponent v` is irreducible and admissible.

The conclusion: for every Schwartz–Bruhat function `f` on `GL_{r+1}(K_v)`, the trace of
the local factor `(C.lower Q).ρ v` on the pullback of `f` to the scheme local points,
for `baseSpectralFiniteHaar`, equals the trace of the presented component on `f` for
`finiteIntegralHaar K (r+1) v`. The theorem `cyclicScalarLowerPresentationFactor`
proves it.

Irreducibility and admissibility of the presented component are needed: the
presentation gives an embedded copy of the local component in the summand
(`generalLinearCuspidalPresentationLocalOccurrence`), and the local uniqueness recorded
in the trace factors applies only to irreducible smooth representations occurring in
the summand. The resulting equivalence with `(C.lower Q).ρ v` and
`localFactor_distribution_eq` give the equality of traces.

## The upper factor

`CyclicScalarUpperPresentationFactorStatement` concerns a twist-fixed upper summand `Q`,
a cuspidal operator realization `R` over `L` with a spectral presentation `P`, a linear
map `Φ` to the full cuspidal space of `W`, a finite place `v` of `K` and a place `q` of
`L` above `v` that is the only place above `v`. The adelic quotient of `L` is assumed
compact. The presented representation `P.localComponent q` of `GL_{r+1}(L_q)` is pulled
back to `GL_{r+1}(K_v ⊗_K L)` along `uniqueFiniteLocalMatrixEquiv`, the identification
of the completed tensor algebra with the unique completion; call the result `τ_v`. The
premises are:

- `Φ` is the quotient class map (`IsWeilFormClass`);
- the range of `Φ` lies in the summand `Q`;
- `P.localComponent q` is irreducible and admissible.

The conclusion: `τ_v` is admissible and has a `σ`-intertwiner `B` (`SigmaIntertwiner`
for the local Galois action of `σ` on `K_v ⊗_K L`) such that for every Schwartz–Bruhat
function `φ` on `GL_{r+1}(K_v ⊗_K L)`, the twisted trace of the local factor
`(C.upper Q).ρ v` against the local twist factor `(C.twist Q).A v` on the pullback of
`φ`, for `weilSpectralFiniteHaar`, equals the twisted trace of `τ_v` against `B` on `φ`
for `finiteWeilProductHaar K L (r+1) v`. The theorem
`cyclicScalarUpperPresentationFactor` proves it:
`weilCuspidalPresentationLocalOccurrence_unique` gives the occurrence of the presented
component under the whole local Weil group, local uniqueness identifies it with the
local factor, `localPointsEquiv_twist` carries the local twist to the entrywise Galois
action, and `localFactorTwistedTraceCoordinates` conjugates the selected intertwiner
and transports the twisted trace.

## Detecting tests

`exists_cyclicScalarUpperArchimedeanTraceDetection` assumes that `L/K` is cyclic of
degree `l ≥ 2` with generator `σ` (`IsCyclicAlgebra σ l`, `2 ≤ l`), unramified at the
infinite places, and that the prescribed measures `mF a` and `mL w` on `GL_{r+1}` of
the infinite completions of `K` and `L` are Haar measures. For a twist-fixed upper
summand `Q` it gives a matched pair of archimedean convolutions
`A : MatchedAdelicArchimedeanConvolution K L (r+1) σ l mF mL` such that the tensor of
the upper values of `A`, read on the infinite Weil points, is integrable, its operator
`B` on the archimedean factor of `Q` is trace class, and
`tr(B ∘ (C.twist Q).AInf) ≠ 0`. It applies
`exists_matchedWeilArchimedeanTraceDetection` to the archimedean factor, which occurs
isometrically in the cuspidal space, and to the bijective operator `AInf`.

`exists_cyclicScalarUpperRegularFiniteTest` assumes the proposition
`TwistedTraceRegularNonvanishingStatement` as an explicit premise and
`IsCyclicAlgebra σ l`. For a twist-fixed upper summand `Q` and any finite place `v` of
`K` it gives Schwartz–Bruhat functions `a q` on `GL_{r+1}(L_q)` for the places `q`
above `v` and `f` on `GL_{r+1}(K_v)` such that the product `φ` of the `a q` on
`GL_{r+1}(K_v ⊗_K L)` has `σ`-regular support, `f` has regular support, `φ` and `f` are
concordant for `finiteIntegralHaar K (r+1) v` and `finiteWeilProductHaar K L (r+1) v`,
and the twisted trace of the local factor of `Q` at `v` on the pullback of `φ`, for
`weilSpectralFiniteHaar`, is nonzero. The concordance is for the same normalized finite
measures as the trace identifications above. The proof reads the local factor in matrix
coordinates with `localFactorTwistedTraceCoordinates` and applies
`exists_regularMatchedFiniteTensor_twistedDistribution_ne_zero`.
