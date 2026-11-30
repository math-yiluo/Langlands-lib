# The spherical trace comparison at a place with one place above, for a family of tests

Module `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonFamily`, namespace
`Langlands.TraceFormula`.

This module generalizes `CyclicScalarSphericalTraceComparisonAssemblyStatement` of
`Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonAssembly`. That statement takes as
its test family the regularly supported concordant pairs at `v`. Here the family is an
arbitrary type of pairs of local tests. A family is admissible here when each of its
members is the local pair at `v` of matched finite tests with fixed local pairs at the other
places of the level.

The generalization matters for the choice of tests. Matched finite tests
(`CyclicMatchedFiniteTests`) need two kinds of place in the level. At an elliptic place both
tests are elliptically supported. At cuspidal places the lower test and one upper test have
vanishing constant terms. If the family at `v` consists of elliptic norm test pairs
(`IsEllipticNormTestPair`), then `v` itself can serve as the elliptic place, and the other
places only need to supply the cuspidal tests.

## Setting

The context is that of `Langlands.TraceFormula.CyclicScalarSphericalInsertion` and
`Langlands.TraceFormula.CyclicScalarWeightsAtPlace`:

* number fields `L/K` in one universe with compact adele quotients, `n = r + 1`, and a
  `K`-automorphism `σ` of `L`;
* fixed scalar cuspidal spectra `D` with factored spectra `C`;
* a matched archimedean convolution `A` with integrability proofs `hbF`, `hbE`;
* compactness proofs `hUF`, `hUE` of the integral subgroups, and local Haar data `H`.

In addition there are:

* a finite set `s` of finite places of `K`, a place `v` of `s`, and test pairs `F p`
  (`CyclicFiniteTestPair`) at the places `p` of `s` other than `v`;
* a real number `c`;
* a place `q` of `L` that is the only place above `v`;
* a cuspidal operator realization `U` of `GL_n` over `L` with a spectral presentation `Pu`;
* a type `X` (in any universe) with maps `lowerX` to the Schwartz–Bruhat functions on
  `GL_n(K_v)` and `upperX` to the Schwartz–Bruhat functions on `GL_n(E_v)`, where `E_v` is
  the completed tensor algebra `LocalBaseChangeAlgebra K L (.inr v)`.

Write:

* `τw` for the component of `Pu` at `q`, viewed through `uniqueFiniteLocalMatrixEquiv` as a
  representation of `GL_n(E_v)`;
* `SU` and `SF` for the upper and lower unit supports at `s` (`cyclicScalarUpperUnitSupport`,
  `cyclicScalarLowerUnitSupport`).

## Statement

`CyclicScalarSphericalTraceComparisonFamilyStatement` asserts that the premises below imply
`HasCuspidalSphericalTraceComparison` at `v`. The comparison is for `U` and `Pu`, the measure
`finiteIntegralHaar K n v`, the lower tests `lowerX`, and the twisted traces of `τw` against
`B` at `upperX x` for `finiteWeilProductHaar`. The premises are those of
`CyclicScalarSphericalTraceComparisonAssemblyStatement`, in the same order, except premise 3:

1. `FundamentalLemmaStatement`, `IsCyclicAlgebra σ l` and `CyclicFiniteHaarNormalization`.
2. The factored comparison at every level `t ⊇ s` with coefficient `c`.
3. Every `x : X` is the local pair at `v` of some matched finite tests `P` at `s`. That is,
   the lower test of `P` at `v` is `lowerX x`, the product test
   (`finiteWeilProductTest`) of its upper tests at `v` is `upperX x`, and its local pairs at
   the other places of `s` are the `F p`.
4. An admissibility proof `hτ` and an intertwiner `B` of `τw`.
5. Unramified base change homomorphisms `b` at the places outside `s`.
6. Characters `χU` on `SU` and `χF` on `SF` satisfying:
   * the ratio and vanishing hypotheses of the spherical insertion;
   * the `L¹` bounds;
   * compatibility with the star operation.
7. A summand `i₀ : SU` that its characters determine, whose characters are the Satake
   characters of the parameters of `Pu` at the places above all but finitely many places.
8. The twisted factor of `i₀` at `v` is the twisted trace of `τw` against `B`.
9. The coefficient `cyclicScalarUpperAwayWeight` of `i₀` at `v` for the pairs `F` is nonzero.
10. Cuspidal realizations `S j` with presentations `Dp j` for `j : SF` satisfying:
    * the components at `v` are admissible and irreducible;
    * the classes are injective in `j`;
    * the central characters are unitary;
    * the characters `χF j` are Satake characters off finite sets;
    * the trace factors of `j` at `v` are the traces of the components of `Dp j` at `v`.

## Proof

`cyclicScalarSphericalTraceComparisonFamily` proves the statement by the argument of
`cyclicScalarSphericalTraceComparisonAssembly`, which uses its test family only through
premise 3, member by member. For `x : X`, choose matched tests `P x` as in premise 3. The data
of the comparison are:

* index types `SU` and `SF`, and exceptional set `s`;
* the homomorphisms `b` and the characters `χU`, `χF`;
* the upper and lower weights of `P x` (`cyclicScalarUpperWeight`, `cyclicScalarLowerWeight`
  at `s`), and the coefficient `c`;
* the summand `i₀` with the presentations `Dp`;
* the constant `a = cyclicScalarUpperAwayWeight` of `i₀`, and the lower constants
  `d j = cyclicScalarLowerAwayWeight` of `j`.

The expansions under spherical variation come from `cyclicScalarSphericalInsertion` applied
to `P x`. The upper identity `upper i₀ x = a · twisted x` comes from three facts:

* `cyclicScalarUpperWeight_eq_away`, since the local pairs of `P x` off `v` are the `F p`;
* the equality of the product test of `P x` at `v` with `upperX x`;
* premise 8.

The lower identities come from three facts in the same way:

* `cyclicScalarLowerWeight_eq_away`;
* the equality of the lower test of `P x` at `v` with `lowerX x`;
* the trace identities of premise 10.

The remaining clauses of the comparison are premises.

## Use

With `X = RegularNormConcordantPair` at `v` and the two projections, the statement is
`CyclicScalarSphericalTraceComparisonAssemblyStatement`. With `X` the elliptic norm test pairs
at `v` for the normalized finite Haar measures, premise 3 and the nonvanishing of the local
twisted factors in premise 9 come from `cyclicScalarEllipticTestChoice` of
`Langlands.TraceFormula.CyclicScalarEllipticTestChoice`. That family needs a cusp-form place,
but no place other than `v` with an elliptically supported pair.
