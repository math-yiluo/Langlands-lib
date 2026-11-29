# Factored trace sums for the scalar cuspidal spectra

Let `L/K` be a finite extension of number fields in one universe with a `K`-automorphism
`σ`, let `G` be `GL_{r+1}` over `K` and `W` the Weil restriction of `GL_{r+1}` from `L`
to `K`, both with the scalar central torus, and let
`D : CyclicScalarCuspidalSpectra K L r σ` be fixed spectra as in the module
`CyclicScalarCuspidalSpectralComparison`: Hilbert sum decompositions of the two full
cuspidal spaces into irreducible closed summands, indexed by `D.ordinary` and
`D.twisted`, with the permutation `D.perm` of the upper summands induced by the twist
operator `J`. The upper summands `Q` with `D.perm Q = Q` are called fixed. Let `mF` and
`mL` be measures on `GL_{r+1}` of the infinite completions of `K` and of `L`.

## Padding

For an affine group scheme over `K`, compact open subgroups `U v` of its local point
groups, and finite sets `s ⊆ t` of finite places, `padRestrictedFiniteTests` extends a
family of Schwartz–Bruhat functions indexed by `s` to `t` by the indicators of the
`U v` at the new places. `restrictedSpectralTest_pad` says that the restricted spectral
test (module `CyclicRestrictedSpectralTest`) of the padded family at the level `t`
equals that of the original family at the level `s`, as functions on the adelic points.

## Factors on the fixed spectra

A `CyclicScalarFactoredSpectra K L r σ mF mL D` consists of

- for every lower summand, a `RestrictedCuspidalTraceFactors` (module
  `RestrictedCuspidalTraceFactors`) for `G`;
- for every fixed upper summand, a `RestrictedCuspidalTraceFactors` for `W` and a
  `RestrictedCuspidalTwistFactors` on it, for the local automorphisms `placeAut`, the
  infinite automorphism `infiniteAut` and the twist operator `J`.

All are taken for the integral subgroups `baseSpectralIntegralSubgroup`,
`weilSpectralIntegralSubgroup` and the finite Haar measures `baseSpectralFiniteHaar`,
`weilSpectralFiniteHaar`, which give these subgroups mass one (module
`CyclicFiniteSpectralData`); for the measures on the infinite scheme points obtained
by pulling back the products of the `mF a`, respectively the `mL w`, through the
infinite matrix coordinates; and for the adelic Haar measures.

The trace factors of a summand `Q` contain an irreducible admissible local
representation `ρ_p` at every finite place, an irreducible archimedean factor on a
Hilbert space, a finite exceptional set of places, and a real scale `R.scale > 0`. They
record that for every level `u` containing the exceptional set, the trace on `Q` of the
operator of a restricted spectral test with trace-class archimedean operator `B` and
finite factors `f_p` equals

`R.scale · tr(B) · ∏_{p ∈ u} tr ρ_p(f_p)`.

The twist factors contain local intertwining isomorphisms `A_p` of `ρ_p` with its
twist, a bijective equivariant operator `AInf` on the archimedean factor, a finite
exceptional set containing that of the trace factors, and a complex scale
`T.scale ≠ 0`. They record that the trace on `Q` of the compressed operator composed
with `J` equals

`T.scale · tr(B ∘ AInf) · ∏_{p ∈ u} tr(ρ_p(f_p) A_p)`.

The scales are part of the data of each summand. They are not normalized: rescaling
`AInf` by a nonzero scalar and dividing `T.scale` by it gives other valid twist factors.

`CyclicScalarFactoredSpectraStatement K L r σ mF mL D` says that, given the two
propositions `GeneralLinearIntegralFamilyTopologyStatement` and
`GroupSchemeCuspidalRestrictedTraceFactorizationStatement` and the Haar property of
every `mF a` and every `mL w`, such factored spectra exist. The theorem
`nonempty_cyclicScalarFactoredSpectra` proves it by applying
`restrictedCuspidalTraceFactors` to each lower summand and each fixed upper summand,
with the finite data of `cyclicFiniteSpectralData`. For the twist factors,
`adelicAutFactors` gives the compatibility of the adelic twist with the local and
infinite projections and inclusions, `unitGalois_placeAut_mem_localIntegralFamily` its
stability on the integral subgroups, and `D.perm_spec` together with `D.perm Q = Q`
shows that `J` maps the summand into itself.

## The factored comparison

Fix factored spectra `C`, a starting level `s₀`, a length `l` and a matched pair of
archimedean convolutions `A : MatchedAdelicArchimedeanConvolution K L (r + 1) σ l mF mL`.
Let `bF` and `bE` be the tensors over the infinite places of the lower values
`(A.lower a).value` and of the upper values `(A.upper w).value`
(`archimedeanConvolutionValue`).

`CyclicScalarFactoredSpectralComparisonStatement K L r σ mF mL D C s₀ l A` has the
premises

- `GeneralLinearBaseChangeGlobalMatchingStatement` and
  `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`;
- `IsCyclicAlgebra σ l`;
- every `mF a` and every `mL w` is a Haar measure.

Its conclusion provides compactness of the integral subgroups on both sides and
integrability of `bF` and `bE` read on the infinite scheme points, and then, for the
fixed pair `A`, chooses in this order

- a finite level `s ⊇ s₀`;
- local Haar data `H : CyclicLocalHaarData K L (r + 1)`, equal to `finiteIntegralHaar`
  and `finiteWeilProductHaar` at every finite place and to `mF a` and `A.mWeil a` at
  every infinite place `a`;
- a real number `c > 0`, the global comparison coefficient;

such that for every level `t ⊇ s` and every family
`P : CyclicMatchedFiniteTests K L r σ l H t` of matched finite tests at `t` the
following holds. Let `f₀` be the family `P.lower` and `φ₀` the family of grouped upper
tests of `P`, both read on the scheme local points at the places of `t`. Define

- for a lower summand `Q` with trace factors `R`: the level `u = t ∪ R.exceptional`,
  the family `f` obtained by padding `f₀` to `u`, and the ordinary weight

  `weightF Q = R.scale · tr(B_Q) · ∏_{p ∈ u} tr ρ_p(f_p)`,

  the positive real scale of the summand times the trace of its archimedean operator
  `B_Q` of `bF` times the product of its padded finite traces;
- for a fixed upper summand `Q` with trace factors `R` and twist factors `T`: the
  level `u = t ∪ T.exceptional`, the family `φ` obtained by padding `φ₀` to `u`, and
  the twisted weight

  `weightE Q = T.scale · tr(B_Q ∘ T.AInf) · ∏_{p ∈ u} tr(ρ_p(φ_p) T.A_p)`,

  the nonzero complex scale of the summand times the trace of its archimedean operator
  `B_Q` of `bE` composed with its intertwiner times the product of its padded finite
  twisted traces.

Then there are complex numbers `X` and `Y` such that `weightF` has sum `X` over the
lower summands, `weightE` has sum `Y` over the fixed upper summands, and `Y = c · X`.

The summand scales `R.scale` and `T.scale` belong to `C` and are fixed before any test
is chosen; the coefficient `c` is a single positive real relating the two weighted
totals, chosen after `C`, `s₀` and `A` and before the level `t` and the tests `P`. The
level of padding `u` depends on the summand. The theorem
`cyclicScalarFactoredSpectralComparison` proves the statement.

## Proof of the comparison

`cyclicScalarCuspidalSpectralComparison` gives `s`, `H`, `c` and, for each `t` and `P`,
integrability of the two adelic tensor tests, trace class of their compressions to
every summand, the `HasSum` expansions of the ordinary trace over the lower summands
and of the twisted trace over the fixed upper summands, and the identity between the
two traces with the coefficient `c`. It remains to identify each term with its weight.

The archimedean operators are trace class on the archimedean factor of every summand:
the factor occurs isometrically in the cuspidal space, so `schemeArchimedeanTraceTransport`
applies with the trace-class results `generalLinearCuspidalArchimedeanTraceClass` and
`weilGeneralLinearCuspidalArchimedeanTraceClass` to the smooth tensors of the values of
`A`.

For a lower summand, `baseRestrictedSpectralTest` identifies the lower adelic tensor
test with the restricted spectral test of `bF` and `f₀` at the level `t`, and
`restrictedSpectralTest_pad` identifies that with the restricted spectral test of the
padded family at `u`. The compressed operator is therefore unchanged, and the trace
identity of the trace factors at the level `u ⊇ R.exceptional` gives the ordinary
weight. For a fixed upper summand the same argument with
`cyclicRestrictedSpectralTest` and the trace identity of the twist factors at
`u ⊇ T.exceptional` gives the twisted weight.

This file does not prove the two geometric premises or the two premises of the first
statement; they enter as hypotheses.
