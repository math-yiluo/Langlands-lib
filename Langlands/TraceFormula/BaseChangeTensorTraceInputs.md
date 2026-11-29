# Radical vanishing and Hilbert–Schmidt estimates for base-change tensors

## Radical vanishing

Let `F` be a number field, `s` a finite set of finite places, `b` a compactly supported
continuous function on the infinite adelic general linear group, and `f` a family of
Schwartz–Bruhat functions at the places of `s`; `test F n s b f` is their adelic tensor
with integral indicators outside `s`.

`hasVanishingConstantTerms_globalizationTensor`: if the factor at one place `v` of `s`
has vanishing constant terms, then for all adelic `x` and `y` the local function
`g ↦ test (x · g · y)` at `v` has vanishing constant terms. The complement of the factor
at `v` is constant along this local slice, so the slice is a scalar multiple of a
two-sided translate of the factor at `v`.

`GlobalizationTensorRadicalVanishingStatement` concludes, under the same hypothesis and
for the general linear group scheme over `F`, that the integral of the tensor over every
two-sided translate of the unipotent radical of a proper rational parabolic vanishes
(for the measure `properParabolicHaarMeasure`). The proof applies the local-to-global
theorems `generalLinearCuspFormLocalVanishing` and `generalLinearRadicalIntegralVanishing`.

`WeilGlobalizationTensorRadicalVanishingStatement` is the same conclusion on the Weil
restriction `W` of `GL_{r+1}` from an extension `L` to `K`, for a tensor on the adelic
group of `L` pulled back along `cyclicWeilAdelicHomeomorph`. The proof transfers the
vanishing over `L` by `weilRadicalIntegralVanishing`.

## Hilbert–Schmidt estimate

`WeilGeneralLinearTensorHilbertSchmidtStatement K L r` has the following scope.

- The rank is `r + 1`, so it is positive; the group is `W`, the Weil restriction of
  `GL_{r+1}` from `L` to `K`.
- The Hilbert space is the full cuspidal space of `W` relative to a central split
  torus, the space on which `fullAEL2CuspidalIntegratedAction` acts: the data are a commutative group scheme `T` over `K` with a
  central homomorphism `i : T → W`, an isomorphism of `T` with a split torus on a finite
  index set, and the hypothesis that restriction of rational characters of `W` along `i`
  is injective with image of finite index. The space consists of the cuspidal classes in
  the `L²` space of the quotient of the adelic points of `W` by the rational points and
  the positive part of this central split torus. No estimate is asserted on a space
  without this central quotient.
- The statement assumes `ParabolicDynamicStatement`, that `W` is connected reductive,
  and that Haar measure on the norm-one subgroup of the adelic points of `W` is right
  invariant.
- The test function is the pullback along `cyclicWeilAdelicHomeomorph` of the tensor of a
  smooth compactly supported archimedean kernel on `L` and a compactly supported finite
  test on `L`; it is assumed integrable for Haar measure on the adelic points of `W`.

The conclusion is that the integrated operator `fullAEL2CuspidalIntegratedAction` of
this function on that cuspidal space is Hilbert–Schmidt.

The proof takes the corresponding estimate for `GL_{r+1}` over `L` with its scalar
torus, `generalLinearTensorCuspidalHilbertSchmidt_of_pos`, which requires positive rank.
The positive part of the given central split torus of `W` is carried to the positive
scalars of the adelic group of `L` (`map_positiveImage`), so the two central quotients
correspond. The cuspidal equivalence and the transport of integrated operators in
`WeilCuspidalIntegratedTestTransport`, the comparison of the two Haar measures up to a
positive scalar, and the ideal property of Hilbert–Schmidt operators then transfer the
estimate to `W`.
