# Assembly of the spherical trace comparison at a place with one place above

Module `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonAssembly`, namespace
`Langlands.TraceFormula`.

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
* a cuspidal operator realization `U` of `GL_n` over `L` with a spectral presentation `Pu`.

Write:

* `τw` for the component of `Pu` at `q`, viewed through `uniqueFiniteLocalMatrixEquiv` as a
  representation of `GL_n` of the completed tensor algebra `E_v`;
* `X` for `RegularNormConcordantPair` at `v` for `localGalois`, `l` and the normalized finite
  Haar measures `finiteIntegralHaar` and `finiteWeilProductHaar`;
* `SU` and `SF` for the upper and lower unit supports at `s` (`cyclicScalarUpperUnitSupport`,
  `cyclicScalarLowerUnitSupport`): the summands whose unit (twisted) traces are nonzero at
  every place outside `s`.

## Statement

`CyclicScalarSphericalTraceComparisonAssemblyStatement` asserts that the following premises
imply `HasCuspidalSphericalTraceComparison` at `v` for `U`, `Pu`, the measure
`finiteIntegralHaar K n v`, the test family `X` with lower tests the second components, and
the twisted traces of `τw` against `B` for `finiteWeilProductHaar`.

1. `FundamentalLemmaStatement`, `IsCyclicAlgebra σ l` and `CyclicFiniteHaarNormalization`.
2. The factored comparison at every level `t ⊇ s` with coefficient `c`, as in
   `CyclicScalarSphericalInsertionStatement`.
3. Every `x : X` is the local pair at `v` of some matched finite tests at `s` whose local pairs
   at the other places of `s` are the `F p`.
4. An admissibility proof `hτ` and an intertwiner `B` of `τw`.
5. Unramified base change homomorphisms `b` at the places outside `s`.
6. Characters `χU` on `SU` and `χF` on `SF` with:
   * the ratio and vanishing hypotheses of the spherical insertion;
   * the `L¹` bounds;
   * compatibility with the star operation.
7. A summand `i₀ : SU` with two properties:
   * every summand of `SU` whose characters agree with those of `i₀` is `i₀`;
   * the characters of `i₀` are the Satake characters of the parameters of `Pu` at the
     places above all but finitely many places.
8. The twisted factor of `i₀` at `v`, on `weilSpectralFiniteTest φ`, is the twisted trace of
   `τw` against `B` on `φ`.
9. The coefficient `cyclicScalarUpperAwayWeight` of `i₀` at `v` for the pairs `F` is nonzero.
10. Cuspidal realizations `S j` with spectral presentations `Dp j` for `j : SF` such that:
    * the components at `v` are admissible and irreducible;
    * the classes are injective in `j`;
    * the central characters are unitary;
    * `χF j` is the Satake character of the parameters of `Dp j` at all but finitely many
      places;
    * the trace factor of `j` at `v`, on `baseSpectralFiniteTest f`, is the trace of the
      component of `Dp j` at `v` on `f` for `finiteIntegralHaar`.

## Proof

`cyclicScalarSphericalTraceComparisonAssembly` proves the statement. For `x : X`, choose
matched tests `P x` as in premise 3. The data of `HasCuspidalSphericalTraceComparison` are:

* index types `SU` and `SF`, and exceptional set `s`;
* homomorphisms `b` and characters `χU`, `χF`;
* upper and lower weights of `P x` (`cyclicScalarUpperWeight`, `cyclicScalarLowerWeight` at
  `s`), and coefficient `c`;
* distinguished summand `i₀`, with the presentations `Dp`;
* constant `a = cyclicScalarUpperAwayWeight` of `i₀`, and lower constants
  `d j = cyclicScalarLowerAwayWeight` of `j`.

The clauses follow:

* the expansions under spherical variation come from `cyclicScalarSphericalInsertion`
  applied to `P x`;
* the upper identity `upper i₀ x = a · twisted x` comes from
  `cyclicScalarUpperWeight_eq_away` (the local pairs of `P x` off `v` are `F`), the equality
  of the product test of `P x` at `v` with the upper component of `x`, and premise 8;
* the lower identities come from `cyclicScalarLowerWeight_eq_away`, the equality of the lower
  test of `P x` at `v` with the lower component of `x`, and the trace identities of
  premise 10;
* the remaining clauses are premises.

## Use

The premises are what the Library and the cyclic spectral data provide at a place with one
place above for a `σ`-stable cusp:

* 2 is `cyclicScalarFactoredSpectralComparison`;
* 3 is `uniquePlaceCyclicFiniteTestPair` with the insertion at the elliptic and cusp places;
* 6 is the summand spherical characters;
* 8 is `cyclicScalarUpperPresentationFactor`;
* 9 follows from the nonvanishing of the chosen local twisted traces and of the archimedean
  twisted trace;
* 10 is the presentation of the lower summands.

`HasCuspidalSphericalTraceComparison.to_heckeComparison` and
`heckeExpansionConclusion_of_uniquePlace` then give the conclusion of the Hecke expansion
statement. With the cyclic cuspidal fibre theorem,
`cyclicStableCuspidalSpectralComparison_of_heckeExpansion` gives the local trace sum at
`v`. That sum is derived by factorization from the global identity (6.5) of Arthur–Clozel
(1989), Chapter 1, §6.3, printed p. 57, before the fibre is collapsed. The spherical variation
used for the separation is that of Henniart–Lemaire (2011), II.6.6 and II.6.10.
