# The ambient Weyl group of the quotient torus

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylAmbient`, namespace
`Langlands.Stabilization.TwistedElliptic.EndoscopicTorus`.

## Definitions and basic facts

- `geomT`: the maximal torus `T.R.t` of the quasi-split group, base changed to the
  algebraic closure.
- `isTorus`, `isSplitTorus`, `isClosedSubgroup`: the torus `T.R.T` is a torus and is split
  over the algebraic closure (`Elliptic.DualRealization.isSplitTorus_algebraicClosure`), and
  `T.R.t` is a closed subgroup. These come from `T.admissible`.

## Points carrying the torus to itself

- `Carries.normalizes`: if `T.Carries T x w`, then conjugation by `x` preserves the geometric
  points of the torus.
- `Carries.mem_normalizerPoints`: such an `x` normalizes `geomT`
  (`WeylPoints.mem_normalizerPoints_of_normalizes`).
- `Carries.apply_conorm`: if `x` normalizes `geomT` through `σ`, then
  `w (conorm a) = conorm (σ a)` for every geometric point `a` of the torus. The conjugate of
  `a` is `σ a` (`WeylPoints.conj_onPoints_of_isNormalizingPoint`), and `T.incl` is injective
  under `T.Geometric`.

## Main result

`weyl_finite (hT : T.Geometric) : Finite T.weyl`, the finiteness clause of
`EndoscopicTorus.WeylProperties`. Send `w ∈ T.weyl` to the Weyl action on the character
lattice of a chosen point carrying the torus through `w`. Suppose two elements have the same
image. Their normalizing automorphisms agree, by `WeylPoints.characterAut_injective` for the
split geometric torus. By `Carries.apply_conorm` the two elements then agree on all conorms,
and the conorm is surjective under `T.Geometric`. So the map is injective. Its target, the
image of the Weyl action, is finite by `splitTorusWeylImageFinite`.
