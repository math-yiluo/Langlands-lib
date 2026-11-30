# The weights of the factored cyclic comparison at one place of the level

Module `Langlands.TraceFormula.CyclicScalarWeightsAtPlace`, namespace `Langlands.TraceFormula`.

## Setting

The context is that of `Langlands.TraceFormula.CyclicScalarSphericalInsertion`:

* number fields `L/K` in one universe, `n = r + 1`, and a `K`-automorphism `σ` of `L`;
* fixed scalar cuspidal spectra `D` with factored spectra `C`;
* a matched archimedean convolution `A` with its integrability proofs;
* compactness proofs `hUF`, `hUE` of the integral subgroups;
* local Haar data `H`.

The weights `cyclicScalarLowerWeight` and `cyclicScalarUpperWeight` of matched finite tests
`P` at a level `t` are the summands of the factored comparison
`CyclicScalarFactoredSpectralComparisonStatement`. Each is a product of three things:

* the summand scale;
* an archimedean (twisted) trace;
* the local (twisted) traces at the places of `t ∪ exceptional`, on the tests of `P` padded
  by integral indicators.

Fix a place `v` of `t` and test pairs `F p` (`CyclicFiniteTestPair`) at the places `p` of `t`
other than `v`.

## Definitions

* `cyclicScalarUpperAwayTest` and `cyclicScalarLowerAwayTest` give the local test at each
  finite place:
  * at a place of `t` other than `v`, the grouped upper test (through
    `weilSpectralFiniteTest`), respectively the lower test (through
    `baseSpectralFiniteTest`), of `F`;
  * at every other place, including `v`, the indicator of the integral subgroup.
* `cyclicScalarUpperAwayWeight` (for a fixed upper summand) and
  `cyclicScalarLowerAwayWeight` (for a lower summand) are products of:
  * the summand scale;
  * the archimedean (twisted) trace, exactly as in the weights;
  * the local (twisted) traces of these tests at the places of `t ∪ exceptional` other
    than `v`.

## Results

Let `P` be matched finite tests at `t` whose local pair `P.localPair p` equals `F p` at every
place `p` of `t` other than `v`.

* `cyclicScalarUpperWeight_eq_away`: the twisted weight of every fixed upper summand `Q` at
  `P` equals `cyclicScalarUpperAwayWeight` of `Q` times the twisted trace factor of `Q` at
  `v`. That factor is the twisted trace of the local representation of `Q` at `v`, against
  the twisting operator at `v`, on `weilSpectralFiniteTest` of the product test of
  `P.localPair v`.
* `cyclicScalarLowerWeight_eq_away`: the ordinary weight of every lower summand `Q` at `P`
  equals `cyclicScalarLowerAwayWeight` of `Q` times the trace of the local representation of
  `Q` at `v` on `baseSpectralFiniteTest` of the lower test of `P.localPair v`.

`CyclicScalarWeightsAtPlaceStatement` states both identities for all such `P`, and
`cyclicScalarWeightsAtPlace` proves it. So, as `P` varies with fixed pairs off `v`, every
weight is a fixed coefficient times its factor at `v`.

## Proof

The weight is a product over the subtype of `t ∪ exceptional`; it is rewritten as a product
over the finite set, with the factor at `v` split off by `Finset.mul_prod_erase`. Place by
place, the padded test equals the away test at the places other than `v`:

* at a place `p` of `t` other than `v`, the grouped upper test of `P` at `p` is the product
  test of `P.localPair p`, by definition, and `P.localPair p = F p`;
* at a place outside `t`, both tests are the integral indicator.

At `v` the padded test is the test of `P.localPair v`.

## Use

At the distinguished place `v`, the tests at the level are obtained by inserting an arbitrary
concordant pair at `v` into fixed pairs at the other places. The weights then have the form
needed for the trace identities of `HasCuspidalSphericalTraceComparison`: a fixed coefficient
times the twisted trace at `v`, respectively the ordinary traces at `v`. This separation of
the local factor at `v` leads to the local trace sum at `v`. That sum is derived by
factorization from the global identity (6.5) of Arthur–Clozel (1989), Chapter 1, §6.3,
printed p. 57, before the fibre is collapsed.
