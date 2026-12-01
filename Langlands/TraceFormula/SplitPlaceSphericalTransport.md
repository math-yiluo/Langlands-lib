# Spherical Hecke spectra along isomorphisms of local general linear groups

Module `Langlands.TraceFormula.SplitPlaceSphericalTransport` (namespace
`Langlands.TraceFormula.SplitSphericalTransport`) shows that spherical Hecke
spectra of local realizations are carried along suitable isomorphisms of the
groups `GL_{r+1}` of finite completions, and applies this to the completed
embedding `K_v → L_w` at a place where it is bijective.

## The general transport

Let `F₁`, `F₂` be number fields with finite places `v₁`, `v₂`, and
`f : GL_{r+1}(F₁,v₁) ≃* GL_{r+1}(F₂,v₂)` a group isomorphism such that

* `hsph`: `f g` lies in the spherical subgroup `GL_{r+1}(O₂)` exactly when `g`
  lies in `GL_{r+1}(O₁)` (`Correspondence.sphericalSubgroup` of
  `CompletionPadic.padicField`);
* `hcos`: `f g` lies in the `i`-th standard spherical double coset at `v₂`
  exactly when `g` lies in the `i`-th one at `v₁`, for every `i ≤ r + 1`;
* `hmeas`: `f` carries the Haar measure `sphericalHaar` normalized on
  `GL_{r+1}(O₁)` to the one normalized on `GL_{r+1}(O₂)`;
* `hq`: the two residue fields have the same cardinality.

For local realizations `S` over `F₁` at `v₁` and `T` over `F₂` at `v₂` and a
linear equivalence `B` of their spaces with `B (S(g) x) = T(f g) (B x)`:

* `sphericalVectorsTransportEquiv` restricts `B` to the spherical fixed vectors
  (using `hsph`);
* `standardHeckeOperator_transport`: this restriction intertwines the standard
  spherical Hecke operators (change of variables along `f` in the integrated
  action, using `hcos` and `hmeas`);
* `hasSphericalHeckeSpectrum_transport`: if `S` has the spherical Hecke
  spectrum `s`, so has `T` (the standard Hecke scalars depend on the residue
  cardinality only, `hq`).

`mem_standardDoubleCoset_iff` derives `hcos` from `hsph` and the membership of
the image of each standard diagonal element in the corresponding double coset.

These statements and proofs are those of the Library's arithmetic transport
(`Langlands.Automorphic.CuspidalArithmeticSphericalTransport` and
`Langlands.Global.FiniteAdelicGL.SphericalArithmeticTransport`), written for an
arbitrary isomorphism `f` with the listed properties instead of the transport
along a global field isomorphism.

## Places with bijective completed embedding

Let `v` be a finite place of `K` and `w` a place of `L` above `v` such that the
completed embedding `K_v → L_w` (`FiniteExtension.completionMap v w`) is
bijective. Then:

* `finrank_eq_one_of_bijective`, `ramificationIdx_eq_one_of_bijective`,
  `inertiaDeg_eq_one_of_bijective`: the local degree, ramification index and
  inertia degree of `w` over `v` are one (`localDegree_eq`: local degree =
  ramification index × inertia degree);
* `valuation_completionMap_of_bijective`, `completionMap_mem_integers_iff`: the
  embedding preserves valuations (`FiniteExtension.valuation_completionMap` with
  ramification index one) and integrality;
* `splitCompletionEquiv` is the embedding as a ring isomorphism and
  `splitGeneralLinearEquiv` the induced entrywise isomorphism
  `GL_n(K_v) ≃* GL_n(L_w)`; it satisfies `hsph`
  (`splitGeneralLinearEquiv_mem_sphericalSubgroup_iff`), sends standard diagonal
  elements into the corresponding double cosets
  (`splitGeneralLinearEquiv_standardDiagonal_mem`: the image of a uniformizer
  of `K_v` is a unit multiple of the uniformizer of `L_w`), preserves the
  normalized Haar measures (`measurePreserving_splitGeneralLinearEquiv`, via
  `RankinSelberg.FieldTransport.normalizedCompactOpenHaar_map` and the
  homeomorphism property `BaseChange.degreeOneCompletionEquiv_bicontinuous`),
  and the residue cardinalities agree (`residueCardinality_eq_of_bijective`,
  from the absolute norms and inertia degree one).

`hasSphericalHeckeSpectrum_of_completionPlaceAbove_equiv`: if `A` is a local
realization over `L` at `w`, `B` one over `K` at `v`, and the pullback of `A` to
`GL_{r+1}(K_v)` along the completed embedding (`completionPlaceAboveRepresentation`)
is isomorphic to `B`, then every spherical Hecke spectrum `s` of `B` is one of
`A`. `hasSphericalHeckeSpectrum_power_of_completionPlaceAbove_equiv` states the
same with `s` raised to the inertia degree of `w`, which is one.

`SplitPlaceSphericalTransportStatement` (universe `u`, both fields in `u`)
states the first of these for all data, and `splitPlaceSphericalTransport`
proves it.

## Use

At a finite place `v` of `K` where `K_v ⊗_K L` splits with the cyclic shift
action (`IsCyclicShiftSplit`), every completed embedding `K_v → L_w` is
bijective (`completionMap_bijective_of_cyclicShiftSplit`). In the σ-stable weak
lift (`CuspidalCyclicStableWeakLiftAtPlaceStatement`), the clause on the
components of the lift at split places therefore gives the clause on spherical
spectra at these places.

## Origin

Derived content. That an isomorphism of non-archimedean local fields
transports the spherical Hecke algebra, its standard generators and the
spherical spectra is elementary; the proof follows the Library's arithmetic
transport cited above. The application concerns the split places in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(printed pp. 54–57), where `L ⊗_K K_v ≅ K_v^l` and the local components of the
lift above `v` are identified with the component of `π` at `v`.
