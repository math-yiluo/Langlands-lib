# Spherical insertion in the factored cyclic trace comparison

Module `Langlands.TraceFormula.CyclicScalarSphericalInsertion`, namespace
`Langlands.TraceFormula`. It proves two local lemmas on traces of unit indicators, defines
the weights of the factored comparison and the summands with nonvanishing unit traces, and
states `CyclicScalarSphericalInsertionStatement.{u}` and proves it as
`cyclicScalarSphericalInsertion`. The statement has `FundamentalLemmaStatement.{u, u}`
(module `Langlands.BaseChange.FundamentalLemmaStatement`) as a hypothesis; this module does
not prove it.

## Traces of unit indicators

Let `G` be a Hausdorff, locally compact, totally disconnected topological group with its
Borel σ-algebra and a Haar measure `ν`, `U` a compact open subgroup with `ν U = 1`, and `ρ`
an admissible complex representation of `G`.

- `twistedDistribution_characteristic_of_fixes`: for a linear endomorphism `A` of the space
  of `ρ` fixing every `U`-fixed vector, the twisted trace `twistedDistribution ν ρ hρ A` of
  the indicator `TestFunction.characteristic U.isClopen hU` equals the dimension of the
  space of `U`-fixed vectors.
- `distribution_characteristic_of_mass_one`: the ordinary trace
  `Character.distribution ν ρ hρ` of the same indicator equals that dimension (the case
  `A = 1`).

Proof: when `ν U = 1` the indicator is the unit of the Hecke corner of `U`, the normalized
indicator `HeckeAlgebra.normalizedIndicator`. By
`twistedDistribution_corner_of_preserves_fixedVectors` (module
`Langlands.BaseChange.TwistedCharacter.LinearIndependence`) the twisted trace of a corner
element is the trace, on the `U`-fixed vectors, of its corner action composed with the
restriction of `A`. The corner action of the unit is the identity and the restriction of
`A` is the identity, so the trace is the dimension.

## Setting of the insertion

Let `L/K` be a finite extension of number fields in one universe, `n = r + 1`,
`σ : L ≃ₐ[K] L`, `l` a natural number, `D : CyclicScalarCuspidalSpectra K L r σ`, and
`C : CyclicScalarFactoredSpectra K L r σ mF mL D` factored spectra for families of measures
`mF`, `mL` on `GL_n` of the infinite completions (module `CyclicScalarFactoredSpectra`). Let
`A` be a matched pair of archimedean convolutions, `bF`, `bE` the tensors of its lower and
upper values, `hbF`, `hbE` integrability proofs of `bF`, `bE` read on the infinite scheme
points, `hUF`, `hUE` compactness proofs of the integral subgroups
`baseSpectralIntegralSubgroup K n p` and `weilSpectralIntegralSubgroup K L n p`, and
`H : CyclicLocalHaarData K L n`. The local measures are `baseSpectralFiniteHaar K n p` and
`weilSpectralFiniteHaar K L n p`.

- `cyclicScalarLowerWeight … t P Q`: for matched finite tests
  `P : CyclicMatchedFiniteTests K L r σ l H t` at a finite level `t` and a lower summand
  `Q`, with `R = C.lower Q` and `u = t ∪ R.exceptional`, the number
  `R.scale · tr(B) · ∏_{p ∈ u} tr R.ρ_p(f_p)`, where `B` is the archimedean operator of
  `bF` on the archimedean factor of `R` and `f` is the family of lower tests of `P` read on
  the scheme points and padded to `u` by the integral indicators
  (`padRestrictedFiniteTests`).
- `cyclicScalarUpperWeight … t P Q`: for a fixed upper summand `Q` (one with
  `D.perm Q = Q`), with `R = C.upper Q`, `T = C.twist Q` and `u = t ∪ T.exceptional`, the
  number `T.scale · tr(B ∘ T.AInf) · ∏_{p ∈ u} tr(R.ρ_p(φ_p) T.A_p)`, where `φ` is the family
  of grouped upper tests of `P` (`finiteWeilLocalTensorTest`) read on the scheme points and
  padded to `u`.

These are the weights `weightF` and `weightE` of `CyclicScalarFactoredSpectralComparisonStatement`,
written as definitions; the conclusion of `cyclicScalarFactoredSpectralComparison` has
exactly the form of the comparison premise below.

For a finite set `s` of finite places, `cyclicScalarLowerUnitSupport … s` is the set of
lower summands whose local trace of the integral indicator is nonzero at every finite place
outside `s`, and `cyclicScalarUpperUnitSupport … s` the set of fixed upper summands whose
local twisted trace of the integral indicator against `(C.twist Q).A p` is nonzero at every
finite place outside `s`.

## Statement

`CyclicScalarSphericalInsertionStatement K L r σ mF mL D C l A hUF hUE hbF hbE H s c`, for a
real number `c`, assumes

1. `FundamentalLemmaStatement.{u, u}`, `IsCyclicAlgebra σ l` and
   `CyclicFiniteHaarNormalization K L r H`;
2. the comparison at every level containing `s`: for every finite `t ⊇ s` and every
   `P : CyclicMatchedFiniteTests K L r σ l H t` there are `X`, `Y` with `HasSum` of the lower
   weights to `X`, `HasSum` of the upper weights to `Y`, and `Y = c · X`;
3. a family `b p q` of homomorphisms from the spherical Hecke algebra of `L_q` to that of
   `K_p`, for the places `p ∉ s` and `q` above `p`, each with ramification index one and an
   unramified base change homomorphism of the inertia degree (`IsUnramifiedBaseChangeHom`);
4. characters `χU i p q` of the spherical Hecke algebras of the `L_q`, for the upper summands
   `i` in the unit support and `p ∉ s`, such that the twisted trace at `p` of the test
   `weilSpectralFiniteTest K L r p (pullback of ⊗_q finiteTowerSphericalTest q r (h q))`
   equals the twisted trace of the integral indicator times `∏_q χU i p q (h q)`;
5. for every fixed upper summand and `p ∉ s`: if the twisted trace of the integral indicator
   vanishes, so does the twisted trace of every such spherical test;
6. characters `χF j p` of the spherical Hecke algebra of `K_p`, for the lower summands `j` in
   the unit support and `p ∉ s`, such that the trace at `p` of
   `baseSpectralFiniteTest K n p (finiteSphericalTest p r x)` equals the trace of the integral
   indicator times `χF j p x`;
7. for every lower summand and `p ∉ s`: if the trace of the integral indicator vanishes, so
   does the trace of every such spherical test.

The conclusion: for every `P : CyclicMatchedFiniteTests K L r σ l H s`, every finite set `S`
of places outside `s` and every family `h p q` of spherical functions on `GL_n(L_q)`, there
are `X`, `Y` such that

- `fun i => cyclicScalarUpperWeight … s P i · ∏_{p ∈ S} ∏_q χU i p q (h p q)` has sum `Y`
  over the upper unit support,
- `fun j => cyclicScalarLowerWeight … s P j · ∏_{p ∈ S} ∏_q χF j p (b p q (h p q))` has sum
  `X` over the lower unit support,
- `Y = c · X`.

The level `s`, the tests `P` and the coefficient `c` are fixed, while the inserted spherical
functions vary. This is the form of the expansion clause of
`HasCuspidalSphericalTraceComparison` (module `CuspidalSphericalTraceAssembly`), with the
excluded finite set equal to `s`.

## Proof

Let `t = s ∪ S`. The theorem `cyclicMatchedFiniteSphericalVariation` (module
`CyclicMatchedFiniteSphericalVariation`), with premises 1 and 3, gives matched tests `Q` at
`t` agreeing with `P` at the places of `s`, with upper tests `finiteTowerSphericalTest q r
(h p q)` and lower test `finiteSphericalTest p r (∏_q b p q (h p q))` at the places of `S`.
Premise 2 at `t` and `Q` gives sums `X`, `Y` with `Y = c · X`.

The private lemmas `upperWeight_eq_padded` and `lowerWeight_eq_padded` rewrite the weight of
a summand at a level `t` whose tests agree with `P` on `s` and are spherical on the rest of
`t` as its scale and archimedean trace times the product, over `s ∪ e ∪ S` (`e` the
exceptional set of the summand), of the local traces of `paddedSphericalTests`: the tests of
`P` on `s`, the spherical tests on `S`, the integral indicators elsewhere. The same lemmas
with `t = s` and `S = ∅` give the weights of `P`.

Off its exceptional set a summand has local trace one on the integral indicator: the trace
factors record `ν(U_p) = 1` and a one-dimensional space of fixed vectors
(`unitFixedLine`), the twist factors record that `T.A_p` fixes the fixed vectors
(`unitNormalized`), and the lemmas of the first section apply. For a summand in the unit
support, `paddedSphericalTraceWeights` (module `PaddedSphericalTraceWeights`), with the ratio
formulas 4 and 6 (for the lower side the character of a product is the product of the
characters, in the commutative spherical Hecke algebra), shows that its weight at `t` is its
weight at `s` times its spherical eigenvalues. For a summand outside the unit support the
integral indicator has trace zero at some place `p ∉ s`; this place lies in the exceptional
set, premise 5 or 7 makes the trace of the inserted test zero as well, and
`paddedSphericalTrace_eq_zero_of_place` shows that its weight at `t` is zero. Hence
`hasSum_restrict_summands` restricts the two sums at `t` to the unit supports, where the
terms are the products in the conclusion.

## Origin

The statement is internal to the Library's models. It is the step of the comparison of
trace formulas in which the test functions at the unramified places outside a fixed finite
set vary through the spherical Hecke algebras, while the archimedean factors and the tests
at the finite set stay fixed, so that the comparison becomes an identity between sums of
spherical eigenvalues: Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter 1, §6.3, proof of Theorem 6.2 (printed pp. 55–57),
leading to the identity (6.5); compare Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle* (Mém. SMF 124, 2011), Chapitre II, §6. The
local trace of the unit of a Hecke corner is the dimension of the fixed vectors, a standard
fact of the representation theory of totally disconnected groups.
