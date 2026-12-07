# Factored spectral comparison for cyclic automorphic induction

Let `L/K` be an extension of number fields of degree `l + 1` with a `K`-basis `b` of `L`
indexed by `Fin (l + 1)`, `H = GL_{m+1}` over `L` and `G = GL_{(m+1)(l+1)}` over `K`, the lower
rank being written `N = (m + 1) * l + m + 1`. The local data `ι_i`, `ω_i`, `μG i`, `μH i`, `Δ_i`
are those of `CyclicInductionTensorTraceComparison`; here `ω` is the unitary character
`adelicUnitaryDeterminant detChar` of `G(𝔸_K)` attached to a Hecke character `detChar` of finite
order, and `J` the multiplier by `ω` (`positiveQuotientCharacterMultiplier`). Archimedean
measures `νK`, `νL` on `GL_N(K_∞)` and `GL_{m+1}(L_∞)` give the measures `mInf` on the
archimedean group-scheme points through `GeneralLinearGroupPoints.infiniteHomeomorph`. `s` is a
finite set of finite places of `K`, `SU` the places of `L` above `s`, and `U_p` the integral
subgroups.

The theorem combines the trace identity for tensor tests at enlarged levels with the spherical
expansions of the ordinary cuspidal trace of `H` and of the determinant-twisted cuspidal trace
of `G`, in the summation forms `CuspidalSphericalExpansionSums` and
`DeterminantSphericalExpansionSums` of `CyclicInductionFactoredSpectralLevel`. The result is an
identity between the two spectral sums, with the spherical Hecke character values at finitely
many places outside `s` as free variables.

## Statement

`CyclicInductionFactoredSpectralComparisonStatement` takes:

- on the upper side, cuspidal summands `DL`, local factors `CL` and unital complex algebra
  characters `χL` of the spherical Hecke algebras at `w ∉ SU`, indexed by the summands with
  nonzero `U_w`-fixed vectors at all such places, satisfying `CuspidalSphericalExpansionSums`
  at the level `SU`;
- on the lower side, the character-twisted spectra `DK`, local factors `CK` of the summands
  fixed by the twist, finite sets `badK`, complex-linear automorphisms `AK` of the local
  factor spaces, scalars `cK` and unital complex algebra characters `χK` of the spherical
  Hecke algebras, satisfying `DeterminantSphericalExpansionSums` at the level `s`;
- the level tests `CyclicInductionLevelTests` at every level `∞ ∪ s'` with `s ⊆ s'`, with the
  conclusion `CyclicInductionTraceIdentity … J c` for a real number `c`;
- `νK` and `νL` Haar;
- tensor tests as in `CyclicInductionTensorTraceComparisonStatement`: smooth archimedean factors
  `bK a`, `bL w` (`IsSmoothInfiniteLocalTest`) whose tensors are convolutions of smooth compactly
  supported kernels and which match at each infinite place; lower finite factors `fK v`,
  `v ∈ s`; a finite index type `Idx`, coefficients `cU k` and upper finite factors `fL k w`,
  `w ∈ SU`, whose grouped products combine to functions `FU v` matched with `fK v` at each
  `v ∈ s`; a place `v₀ ∈ s` where `fK v₀` vanishes outside the regular semisimple set and the
  nonzero locus of `FU v₀` has regular semisimple image under the restriction embedding;
  separate witnesses for vanishing constant terms and regular elliptic support on each side.
  Each lower witness is a place in `s`. Each upper witness is a place in `SU` where the
  corresponding property holds for every `fL k`;
- integrability of the archimedean tensors `⊗_a bK a` and `⊗_w bL w` for `mInf`;
- a finite set `T` of places of `K` outside `s`, spherical Hecke elements `h p` of `GL_N(K_p)`,
  and finitely supported combinations `u p` of tuples `α = (α_q)_{q | p}` of spherical Hecke
  elements of `GL_{m+1}(L_q)` at the places `q` of `L` above `p`, such that for `p ∈ T` the
  spherical test of `h p` matches (`AreWeightedTransferMatching`) the function
  `x ↦ ∑_α u_p(α) ∏_{q | p} (spherical test of α_q)(x_q)` on `GL_{m+1}(K_p ⊗_K L)`.

It concludes that there are `A, B ∈ ℂ` such that

- the upper weights, over the summands `Q` spherical outside `SU`,
  `(∑_k cU k · scale(Q) · archimedeanFactorTrace(CL Q, ⊗ bL) · ∏_{w ∈ SU ∪ exc(Q)} tr π_{Q,w}(f_{k,w}⁰))
  · ∏_{p ∈ T} ∑_α u_p(α) ∏_{q | p} χL_{Q,q}(α_q)`
  have sum `A`, where `f_{k,w}⁰` is `fL k w` at `w ∈ SU` and the unit test elsewhere;
- the lower weights, over the twist-fixed summands `Q` spherical outside `s`,
  `cK(Q) · archimedeanFactorTrace(CK Q, ⊗ bK) · ∏_{p ∈ s ∪ badK(Q)} tr (π_{Q,p}(f_p⁰) ∘ AK_{Q,p})
  · ∏_{p ∈ T} χK_{Q,p}(h p)`
  have sum `B`, where `f_p⁰` is `fK p` at `p ∈ s` and the unit test elsewhere;
- `A = (l + 1) · c · B`.

The full spherical expansions supply maps `AK` satisfying local covariance and identify `χL`
and `χK` with the spherical eigencharacters through their local trace identities. The comparison
uses the `HasSum` clauses for these data.

The sums are `HasSum` in `ℂ`. The variables at the places of `T` are the character values
`χL_{Q,q}(α_q)` and `χK_{Q,p}(h p)`; the weights at the places of `s` and outside `s ∪ T` are
those of the fixed tests and of the unit tests.

## Proof

`cyclicInductionFactoredSpectralComparison` proves the statement.

`levelTraceComparison` applies the trace identity for tensor tests at the level `s ∪ T`, with
the lower tests `levelLowerTests` and the upper tests `levelUpperTests … k` indexed by
`k = (k₁, α)`, `k₁ ∈ Idx` and `α p` in the support of `u p`, with coefficients
`cU k₁ ∏_{p ∈ T} u_p(α p)`. It gives the integrability, trace class property and cuspidal image
for every upper test, the integrability of their combination, a number `z` with
`LowerLevelPackage` for the lower test, and `tr R_H(∑_k …) = (l + 1) · c · z`. The trace of the
combination is the combination of the traces
(`operatorTrace_integratedIsometricAction_linearCombination`).

**Lower expansion** (private `lowerExpansionAtLevel`). `lowerLevelPackage_restricted` restates
the package for the restricted test of the insertion of `h` at `T` into the fixed tests `fK`
(`lowerLevelTest_eq`). The archimedean operators of all summands are trace class
(`schemeArchimedeanTraceTransport` with `generalLinearCuspidalArchimedeanTraceClass` and
`archimedeanSmoothTensor`). The clause `DeterminantSphericalExpansionSums` with the fixed tests
`fK` at `s`, the set `T` and the elements `h` then gives the lower weights with sum `z`; the
padded tests are the tests `f_p⁰` of the statement.

**Upper expansion** (private `upperExpansionAtLevel`). For each index `k`, `upperLevelTest_eq`
identifies the upper test with the restricted test of the insertion of
`tailSphericalElement u k₂` at the places `tailPlacesAbove T` of `L` above `T` into the fixed
tests `fL k₁`, and `CuspidalSphericalExpansionSums` gives weights with the eigenvalue factor
`∏_{w above T} χL_{Q,w}(tailSphericalElement u k₂ w)`, summing to `tr R_H(f_k)`. Grouping the
places above `T` by the places of `T` (`prod_tailPlacesAbove`,
`tailSphericalElement_tailPlaceAbove`) turns this factor into
`∏_{p ∈ T} ∏_{q | p} χL_{Q,q}((α p)_q)`. The finite sum over `k` of these expansions, with the
coefficients `cU k₁ ∏_p u_p(α p)`, is rearranged into the upper weights of the statement by the
private lemma `sum_mul_prod_finsupp_eq`, a form of `sum_prod_finsupp_expand`.

With `A` the sum of the upper weights and `B = z`, the identity `A = (l + 1) · c · B` is the
trace identity at the level `s ∪ T`.

## Source

This is the comparison of spectral sums in the proof of automorphic induction by
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)* (1995),
§8.10–8.13: the trace identity of 7.7, applied to tests with spherical components at finitely
many further places, is expanded on both sides by the spherical expansions, so that the
spherical Hecke eigenvalues at those places become variables. The form with the eigenvalues at
a finite set `T` of places, before any separation of the variables, is internal to the Library.
