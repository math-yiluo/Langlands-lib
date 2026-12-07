# Level trace comparison for the factored spectral comparison of cyclic induction

Let `L/K` be an extension of number fields of degree `l + 1` with a `K`-basis `b` of `L`
indexed by `Fin (l + 1)`, let `H = GL_{m+1}` over `L` and `G = GL_{(m+1)(l+1)}` over `K`. The
local data (embeddings `ι_i`, the restrictions `ω_i` of a character `ω` of `G(𝔸_K)`, local
measures `μG i`, `μH i`, transfer factors `Δ_i`) are those of
`CyclicInductionTensorTraceComparison`. This module contains the definitions and lemmas used by
`CyclicInductionFactoredSpectralComparison`: the summation clauses of the two spherical
expansions, the tensor tests obtained by inserting spherical tests at a finite set `T` of
places outside a level `s`, and the trace identity for tensor tests at the enlarged level
`s ∪ T`.

The lower rank is written `(m + 1) * l + m + 1` here and in
`CyclicInductionFactoredSpectralComparison`, the form in which the spherical Hecke algebras of
the expansions are indexed (`GL_{r+1}` with `r = (m + 1) * l + m`).
`CyclicInductionTensorTraceComparison` uses the rank `(m + 1) * (l + 1)`; the two are equal
natural numbers, and `levelTraceComparison` passes from one to the other.

## Local instances

The file declares as local instances (`factoredSpectralAffine`, `factoredSpectralSmooth`,
`factoredSpectralMeasurable`, `factoredSpectralBorel`, `factoredSpectralLocallyCompact`,
`factoredSpectralTotallyDisconnected`, `factoredSpectralHaar`) the affineness and smoothness of
the general linear group schemes `cyclicBaseGroup F n`, the Borel measurable structure, local
compactness and total disconnectedness of their points at a finite place, and the Haar property
of `baseSpectralFiniteHaar F n p`; and, in the section of the comparison, the Borel structure on
`GeneralLinear n R` (`factoredSpectralMatrixMeasurable`, `factoredSpectralMatrixBorel`). A module
using the definitions below activates them with `attribute [local instance]`.

## The expansion clauses

Fix a number field `F`, `r : ℕ`, the central torus data `Z, i, hi, I, e, hc` of `GL_{r+1}`, a
measure `mInf` on the archimedean points, a Haar measure `ν` on the adelic points and a finite
set `s` of finite places. `U p` is the integral subgroup `baseSpectralIntegralSubgroup F (r+1) p`.

- `archimedeanFactorTrace C hb`: for local factors `C` of a cuspidal summand `P`
  (`RestrictedCuspidalTraceFactors`) and an `mInf`-integrable archimedean test `b`, the trace of
  the integrated operator `∫ b(g) σ(g) dg` of the archimedean representation `σ` of `C`
  (`integratedIsometricAction`).
- `CuspidalSphericalExpansionSums D C χ` takes cuspidal summands `D`, local factors `C` and
  unital complex algebra characters `χ` of the spherical Hecke algebras, indexed by the
  summands with nonzero `U p`-fixed vectors at every place `p ∉ s`. For every archimedean
  test `b` whose archimedean operators are trace class for all
  summands, every family `fixed` of local tests at the finite places, every finite set `t` of
  places outside `s` and spherical Hecke elements `h p`, let `f` be the finite tests
  `restrictedSphericalFiniteTests` (the tests `fixed p` at `p ∈ s`, the spherical test of `h p`
  at `p ∈ t`) at the level `s ∪ t` (`restrictedSphericalLevel`). If the restricted test
  (`restrictedSpectralTest`) of `b` and `f` is `ν`-integrable and its integrated operator `R` on
  `L²` is trace class with cuspidal image, then the weights
  `scale(Q) · archimedeanFactorTrace(C Q, b) · ∏_{p ∈ s ∪ exc(Q)} tr π_p(f_p⁰) · ∏_{p ∈ t} χ_Q,p(h p)`
  of the summands spherical outside `s` sum to `tr R`. Here `f_p⁰` is `fixed p` at `p ∈ s` and the
  characteristic function of `U p` elsewhere (`paddedSphericalTests`), and the local traces are
  `Character.distribution`.
- `DeterminantSphericalExpansionSums D C bad A c χ` is the same for the trace twisted by the
  determinant character: `D` are the spectra `GeneralLinearCharacterCuspidalSpectra` for the
  unitary character `ω = adelicUnitaryDeterminant detChar`, the sum runs over the summands fixed
  by the twist that are spherical outside `s`, the weights are
  `c(Q) · archimedeanFactorTrace(C Q, b) · ∏_{p ∈ s ∪ bad(Q)} tr (π_p(f_p⁰) ∘ A_{Q,p}) · ∏_{p ∈ t} χ_Q,p(h p)`
  (`twistedDistribution` with the supplied complex-linear automorphisms `A`), and the sum is
  `tr (R ∘ J)` with `J` the multiplier by `ω` (`positiveQuotientCharacterMultiplier`). Here `χ`
  again consists of unital complex algebra characters.

With the archimedean weight unfolded, these are the summation clauses of
`GeneralLinearCuspidalSphericalExpansionStatement` and
`GeneralLinearDeterminantSphericalExpansionStatement`. The full expansions supply the
identification of the `χ` values with spherical traces. The full determinant-twisted expansion
also supplies local covariance for `A`.

## Helpers

- `mem_level_of_mem`, `mem_level_of_tail`, `tail_mem_of_mem_level`: membership in `s ∪ T`.
- `prod_restrictedSphericalLevel`: a product over `s ∪ T` is the product over `s` times the
  product over `T`.
- `sum_prod_finsupp_expand`: `∑_k (c_{k₁} ∏_p u_p(k₂ p)) (X_{k₁} ∏_p Y_p(k₂ p)) =
  (∑_{k₁} c_{k₁} X_{k₁}) ∏_{p ∈ T} ∑_α u_p(α) Y_p(α)`, the sum running over `k = (k₁, k₂)` with
  `k₂` a choice of an element of the support of each finitely supported `u_p`.
- `operatorTrace_integratedIsometricAction_linearCombination`: the trace of the integrated
  operator of a finite linear combination of integrable weights whose integrated operators are
  trace class is the linear combination of the traces.

## Places above `T`

For a place `p ∉ s` of `K` and a place `q` of `L` above `p`, `tailPlaceAbove p q` is `q` as a
place outside the places `SU` of `L` above `s`; `tailPlaceBelow w` is the place of `K` below such
a place `w`, and `tailPlaceAsAbove w` is `w` as a place above it. `tailPlacesAbove T` is the
finite set of places of `L` above `T`; `mem_tailPlacesAbove` characterizes it,
`preimage_restrictedSphericalLevel` says that the places of `L` above `s ∪ T` are `SU` together
with `tailPlacesAbove T`, and `prod_tailPlacesAbove` groups a product over `tailPlacesAbove T` by
the places of `T`. For finitely supported families `u p` of tuples `α` of spherical Hecke
elements at the places above `p`, and a choice `α p` in the support of each `u p`, `p ∈ T`,
`tailSphericalElement u α w` is the component at `w` of `α p` for `w` above `p ∈ T`, and `1` at
the other places (`tailSphericalElement_tailPlaceAbove`).

## Tests at the enlarged level

- `levelLowerTests r T fK h`: at `v ∈ s ∪ T`, the test `fK v` if `v ∈ s` and the spherical test
  `finiteSphericalTest v r (h v)` otherwise (`levelLowerTests_of_mem`,
  `levelLowerTests_of_not_mem`).
- `levelUpperTests T fL u k` for `k = (k₁, α)`: at a place `w` of `L` above `s ∪ T`, the test
  `fL k₁ w` if `w ∈ SU` and the spherical test of `tailSphericalElement u α w` otherwise.
- `tailTensorTest p α`: the tensor over the places `q | p` of the spherical tests of `α q`, read
  on `GL_{m+1}(K_p ⊗_K L)` through `finiteTensorGLCoordinates`.
- `levelMiddleTests T FU u`: at `v ∈ s ∪ T`, `FU v` if `v ∈ s` and `∑_α u_v(α) · tailTensorTest v α`
  otherwise; `levelMiddleTests_coe_of_not_mem` evaluates the latter.
- `levelTensorSum`: if `∑_k cU k ∏_{v ∈ s} F_{k,v}(x_v) = ∏_{v ∈ s} FU v (x_v)` with `F_{k,v}` the
  grouped upper tests (`finiteWeilLocalTensorTest`), then the same identity holds at the level
  `s ∪ T` for the coefficients `cU k₁ ∏_{p ∈ T} u_p(α p)`, the tests `levelUpperTests` and the
  grouped tests `levelMiddleTests`. The proof splits the products over `s ∪ T`
  (`prod_restrictedSphericalLevel`), identifies the grouped upper tests at `v ∈ s` with those of
  `fL k₁` and at `p ∈ T` with the products of spherical tests of the components of `α p`
  (`tailSphericalElement_tailPlaceAbove`), expands with `sum_prod_finsupp_expand`, and applies the
  identity at `s`.
- `lowerLevelTest_eq` and `upperLevelTest_eq`: the tensor test (`test`) with the archimedean
  factor `archimedeanTensorTest` and the finite factors `levelLowerTests` (resp.
  `levelUpperTests … k`), read through `GeneralLinearGroupPoints.adelicHomeomorph`, is the
  restricted test `restrictedSpectralTest` of the spherical insertion of `h` (resp. of
  `tailSphericalElement u k₂` at `tailPlacesAbove T`) into the fixed tests `fK` (resp. `fL k₁`),
  completed by the unit tests. Both rest on `baseRestrictedSpectralTest` and
  `baseSpectralSphericalTest_eq_baseSpectralFiniteTest`; on the upper side the level is
  transported along `preimage_restrictedSphericalLevel`.

## The trace identity at the enlarged level

`LowerLevelPackage n … s' bA f z` collects, for the tensor test of rank `n` with archimedean
factors `bA` and finite factors `f` at `s'`, its integrability, the trace class property and the
cuspidal image of its integrated operator `R_G`, and `tr (R_G ∘ J) = z`. Its rank is a
parameter. `lowerLevelPackage_restricted` restates the package at rank `r + 1`, for the tests
`levelLowerTests`, for the restricted test of `lowerLevelTest_eq`, in the form taken by the
hypotheses of `DeterminantSphericalExpansionSums`.

`levelTraceComparison` assumes the hypotheses of the tensor trace comparison at the level `s`
(the level tests at every level containing `∞ ∪ s` with the conclusion
`CyclicInductionTraceIdentity`, matching archimedean tests that are convolutions of smooth
kernels, the summation identity of the grouped upper tests, matching at `s`, and the support
conditions at places of `s`), together with spherical elements `h p` at the places `p ∈ T` and
finitely supported combinations `u p` such that the spherical test of `h p` matches
`x ↦ ∑_α u_p(α) ∏_{q | p} (spherical test of α q)(x_q)`. It concludes that for every index
`k` the upper tensor test at the level above `s ∪ T` is integrable with trace class integrated
operator of cuspidal image, that the combination `∑_k cU k₁ ∏_p u_p(α p) f_k` is integrable,
and that there is `z` with `LowerLevelPackage` at the rank `(m + 1) * l + m + 1` for the lower
tests `levelLowerTests` and
`tr R_H(∑_k cU k₁ ∏_p u_p(α p) f_k) = (l + 1) · c · z`.

The proof transfers the hypotheses to the level `s ∪ T`: matching at `v ∈ s` is the hypothesis
at `s`, and at `p ∈ T` the matching of the spherical tests. The summation identity is
`levelTensorSum`. The regular semisimple witness and the lower witnesses for the cusp-form
and elliptic conditions lie in `s`. The upper witnesses for the cusp-form and elliptic
conditions lie above `s`. The tests at all these places are unchanged
(`levelLowerTests_of_mem`, `levelUpperTests_of_mem`,
`levelMiddleTests_of_mem`). `cyclicInductionTensorTraceComparison` at the level `s ∪ T` (whose
level tests are among the hypotheses) gives the conclusion at the rank `(m + 1) * (l + 1)`, and
the lower facts are repackaged as `LowerLevelPackage` at the equal rank `(m + 1) * l + m + 1`.

## Source

The spherical expansions are those of Henniart–Herb, *Automorphic induction for GL(n)*, §8.10,
as stated in `GeneralLinearCuspidalSphericalExpansionStatement` and
`GeneralLinearDeterminantSphericalExpansionStatement`; the trace identity is Henniart–Herb
(1995), 7.7, in the form of `CyclicInductionTensorTraceComparison`. The insertion of spherical
tests at finitely many places and the bookkeeping of this module are internal to the Library.
