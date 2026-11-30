# The elliptic family of tests at a place with one place above

Module `Langlands.TraceFormula.CyclicScalarEllipticTestChoice`, namespace
`Langlands.TraceFormula`.

The module concerns a place `v` of `K` with exactly one place of `L` above it. There, the
family of elliptic norm test pairs is a test family for the cyclic spherical trace comparison
(see `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonFamily`). The module also
converts a comparison for this family into `CyclicBaseChangeSphericalComparisonAt`.

## Setting

The context is that of `Langlands.TraceFormula.CyclicScalarAuxiliaryTests`:

* number fields `L/K` in one universe, `n = r + 1`, and a `K`-automorphism `σ` of `L`;
* archimedean measures `mF`, `mL`, fixed scalar cuspidal spectra `D` with factored spectra
  `C`, an integer `l`, and local Haar data `H`;
* a finite set `s` of finite places of `K` with places `v` and `aux` of `s`.

Write:

* `F_v` for the completion of `K` at `v` and `E_v` for the completed tensor algebra
  `LocalBaseChangeAlgebra K L (.inr v)`;
* `Xell` for the subtype of pairs `(φ, f)` of Schwartz–Bruhat functions on `GL_n(E_v)` and on
  `GL_n(F_v)` satisfying `IsEllipticNormTestPair` for `localGalois K L σ (.inr v)`, `l`,
  `finiteIntegralHaar K n v` and `finiteWeilProductHaar K L n v`. The conditions are:
  * `φ` is supported in the `σ`-elliptic set;
  * `f` is supported in the regular elliptic set, with determinants in the norm image;
  * `φ` and `f` are concordant for these measures.

## Insertion of the elliptic pairs

`cyclicScalarAssembly_insert_elliptic` has the following hypotheses:

* `aux ≠ v`, and `F` is a family of `CyclicFiniteTestPair`s at the places of `s` other
  than `v`;
* `v` has exactly one place above it;
* the local Haar data at `v` are the normalized measures `finiteIntegralHaar` and
  `finiteWeilProductHaar`;
* the pair `F aux` has a lower test with vanishing constant terms and an upper test with
  vanishing constant terms at a place `q` above `aux`.

Under these hypotheses, every `x : Xell` is the local pair at `v` of some
`CyclicMatchedFiniteTests` at `s` whose local pairs at the other places of `s` are the `F p`.
That is, its lower test at `v` is the second component of `x`, the product test
`finiteWeilProductTest` of its upper tests at `v` is the first component, and its local pair
at each `p ≠ v` is `F p`.

The proof has two steps:

* `uniquePlaceCyclicFiniteTestPair` turns the concordant pair `x` into a
  `CyclicFiniteTestPair` `B` at `v` with the same lower test and product test;
* `exists_matchedFiniteTests_insert_elliptic` inserts `B` at `v` into matched finite tests
  with the pairs `F` elsewhere. The place `v` is the elliptic place, since both components of
  `x` are elliptically supported, and `aux` is the cuspidal place.

## Choice of the fixed tests

`CyclicScalarEllipticTestChoiceStatement` takes the hypotheses of
`CyclicScalarAuxiliaryTestsStatement`. These are:

* `aux ≠ v`;
* the twisted supercuspidal cusp-form matching statement and twisted regular nonvanishing;
* `IsCyclicAlgebra σ l`;
* normalized local Haar data at every finite place: `H.base p = finiteIntegralHaar K n p` and
  `H.upper p = finiteWeilProductHaar K L n p` for every finite place `p` of `K`;
* a cuspidal operator realization `U` over `L` with a spectral presentation `P`, and a
  linear map `Φ` from the space of `U` to the full cuspidal `L²` space `SE` of the Weil
  restriction `W = Res_{L/K} GL_n`, subject to two conditions:
  * for every `f`, `Φ f` is the quotient `L²` class of the realized continuous function of
    `f` (`IsWeilFormClass K L r Z zE (Φ f) (U.realization.toContinuous f)`): there is a
    continuous function on the positive-central rational quotient of `W` whose pullback to
    `W(𝔸_K)` is that function read through the identification `W(𝔸_K) ≅ GL_n(𝔸_L)`, and
    `Φ f` agrees with it almost everywhere;
  * the range of `Φ` lies in the twist-fixed summand `Q` (one with `D.perm Q = Q`);
* a place `q` of `L` that is the only place above `aux`, at which the component of `P` is
  supercuspidal.

The adelic quotient of `L` is assumed compact (an instance hypothesis
`CompactSpace (AdeleQuotient L)` in this section).

It adds the hypothesis that `v` has exactly one place above it. The conclusion is a family
`F` of pairs at the places of `s` other than `v` with two properties:

* every `x : Xell` is the local pair at `v` of matched finite tests at `s` with the pairs `F`
  elsewhere, in the sense of `cyclicScalarAssembly_insert_elliptic` above;
* for each `p ≠ v`, the upper twisted factor of `Q` at `p` does not vanish on `F p`: the
  twisted distribution of `(C.upper Q).ρ p` against `(C.twist Q).A p`, for the measure
  `weilSpectralFiniteHaar K L n p`, is nonzero at the product test `finiteWeilProductTest` of
  the upper tests of `F p`, read on the scheme local points (`weilSpectralFiniteTest`).

The proof is `cyclicScalarAuxiliaryTests`, which fixes `F` with the cusp-form conditions at
`aux` and the nonvanishing factors, followed by `cyclicScalarAssembly_insert_elliptic`.

These are premise 3 and the local factors of premise 9 of
`CyclicScalarSphericalTraceComparisonFamilyStatement` for the family `Xell`, with
lower tests the second components and upper tests the first components.

## Comparison at the arithmetic place

`cyclicBaseChangeSphericalComparisonAt_of_uniquePlace` concerns a finite place `p` of `K` with
exactly one place `w` of `L` above it, a cuspidal realization `T` over `L`, and a presentation
`P` of `T`. Write `τw` for the component of `P` at `w`, viewed through
`uniqueFiniteLocalMatrixEquiv` as a representation of `GL_n(E_p)`. The theorem assumes that the adelic quotients of `K` and of `L` are compact (instance
hypotheses `CompactSpace (AdeleQuotient K)` and `CompactSpace (AdeleQuotient L)`), and takes
a witness `hσ : IsCyclicAlgebra σ l` as an explicit argument. The hypothesis is:

* an admissibility proof `hτ` and an intertwiner `B` of `τw` with its twist by
  `localGalois K L σ (.inr p)`;
* `HasCuspidalSphericalTraceComparison` at `p` for `T`, `P` and `finiteIntegralHaar K n p`.
  Its test family is `Xell` at `p`, its lower tests are the second components, and its
  twisted term is the twisted trace of `τw` against `B` for `finiteWeilProductHaar K L n p`
  at the first components.

The conclusion is `CyclicBaseChangeSphericalComparisonAt hσ P w`. That proposition is stated
on `K_p ⊗[K] L` with its module topology, the automorphism
`Algebra.TensorProduct.congr AlgEquiv.refl σ`, and the representation of `P` at `w` through
`tensorComponentMap`. These agree definitionally with the coordinates above. The proof
supplies `hτ`, `B`, the two normalized Haar measures and the hypothesis.
