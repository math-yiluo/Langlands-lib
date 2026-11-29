# Compact bounds for adelic tests and their positive averages

## Setting

Let `K` be a number field, `G` an affine group scheme over `K`, `s` a finite
set of finite places of `K`, and `U v` a subgroup of `G(K_v)` for every
finite place `v`. The statement
`AdelicSmoothingCompactBoundsStatement K G s U` quantifies over

* a commutative group scheme `T` with a homomorphism `i : T → G` whose
  restriction of rational characters is injective with image of finite
  index, and an isomorphism of `T` with a split torus on a finite index
  type (the data of the norm-one subgroup `normOneSubgroup K G` and of the
  positive average `normOnePositiveAverage`);
* the hypothesis that the tail `finiteTensorTail K G s U`, the set of finite
  adelic points whose coordinates outside `s` lie in `U`, is clopen in the
  finite adelic group;
* the hypothesis that the set of finite adelic points all of whose
  coordinates lie in `U` is compact;
* a compact subset `CInf` of the infinite adelic group;
* for each `v ∈ s` a compact clopen subset `sets v` of `G(K_v)`.

Let `Ω` be the set of adelic points whose infinite part lies in `CInf`,
whose coordinates outside `s` lie in `U`, and whose coordinate at each
`v ∈ s` lies in `sets v`.

## Statement

There is a compact subset `C` of the norm-one subgroup such that

* for every `x ∈ C` and `v ∈ s`, the coordinate of `x` at `v` lies in
  `sets v`;
* for every measure `ρ` on the positive points of `T` and every function
  `f` on the adelic group with support in `Ω`, the support of the positive
  average `normOnePositiveAverage K G T i ρ f` is contained in `C`.

The set `C` depends only on `Ω`, not on `ρ` or `f`.

## Proof

The theorem `adelicSmoothingCompactBounds` proves the statement. For
`v ∈ s` take the characteristic function of `sets v`, a Schwartz–Bruhat
function. By `finiteSchwartzTensor_apply` the finite Schwartz tensor of
these functions is their product on the tail and zero off it, so its
support is the box of finite adelic points in the tail with coordinates in
`sets v` for `v ∈ s`; that box is therefore compact (the private lemma
`isCompact_finiteCoordinateBox`). Under the homeomorphism
`AdelicGroupPoints.split` of the adelic group with the product of its
infinite and finite parts, `Ω` is the preimage of the product of `CInf` and
the box, so `Ω` is compact. `positiveAverageOrbitSupport` applied to `Ω`
gives a compact subset `C` of the norm-one subgroup that contains the
support of the positive average of every function supported in `Ω`, and
each of whose points has the same finite coordinates as some point of `Ω`.

## Use

The result bounds, uniformly in the test function, the supports of the
norm-one averages of adelic tests with prescribed compact support at the
infinite places and at finitely many finite places, as needed for the
small-support arguments of Arthur–Clozel (1989), Ch. 1, §4.
