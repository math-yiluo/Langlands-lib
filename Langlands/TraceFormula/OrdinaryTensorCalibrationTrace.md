# Nonvanishing of the ordinary tensor calibration trace

## Setting

Let `K` be a number field, `n` a natural number and `G` the general linear
group scheme of rank `n` over `K`. `OrdinaryTensorCalibrationTraceStatement K n`
assumes the following data.

* `ParabolicDynamicStatement` holds and `G` is connected reductive.
* A commutative group scheme `T`, isomorphic to a split torus, maps to `G` by
  a central morphism whose character restriction is injective with
  finite-index image; the Haar measure of the norm-one subgroup is right
  invariant.
* The Haar measure of the adelic points is the product of a Haar measure
  `mInf` on the infinite adelic group and a Haar measure `mFin` on the
  finite adelic group.
* `a` is a continuous compactly supported function on the infinite adelic
  group, `level` a compact open subgroup of the finite adelic group, and `g`
  an element of the Hecke algebra of `mFin` that is left and right invariant
  under `level`.

Write `adelicSmoothingWeight … g k` for the adelic function whose
archimedean factor is the convolution of `k + 1` copies of `a` and whose
finite factor is `g`, `B g k` for the action of that weight on the cuspidal
space (`adelicSmoothingAction`), and `Tlevel = B q 0` for the level
operator, with `q` the normalized indicator of `level`. The hypotheses are:

1. `Tlevel` is trace class;
2. for every proper rational parabolic subgroup `P` of `G` and all adelic
   points `x` and `y` of `G`, the integral over `b` in the adelic unipotent
   radical of `P`, for the measure `properParabolicHaarMeasure K G hPD hG P`,
   of the weight of `(g, 0)` at `x * b * y` is zero;
3. every point of the topological support of the weight `f` of `(g, 1)` has
   regular elliptic component at a finite place `vEll`;
4. `r` is an element of the rational norm-one subgroup. Let `ρ` be the
   normalized Haar measure of the positive torus
   (`normalizedPositiveHaarMeasure`) and let `normOnePositiveAverage … ρ f`
   be the average of `f` over the positive torus for `ρ`, a function on the
   norm-one adelic group. For every element `q` of the rational norm-one
   subgroup: if there is an `x` in the norm-one adelic group at which the
   average of `f` has a nonzero value at `x⁻¹ * q * x`, then `q` is
   conjugate to `r` by an element of the rational norm-one subgroup;
5. the component of `r` at a finite place `vCusp` is regular elliptic;
6. `f` is a restricted adelic tensor (`IsAdelicFactorization`) over a finite
   set `S` of places containing `vCusp`, with subgroups `U j` and local
   factors `loc j`;
7. for every place `j` of `S` other than `vCusp`, `loc j` takes real
   nonnegative values and is positive at the component of `r`;
8. for every place `j` outside `S`, the component of `r` lies in `U j`;
9. `loc vCusp` is continuous and
   `LocalOrbitalNonvanishingAt K G vCusp (normOneFinitePlaceProjection K G vCusp r) (loc vCusp)`
   holds: for some compatible package of a Haar measure, a centralizer
   measure and a quotient measure, the orbital integral of `loc vCusp` at
   the component of `r` is nonzero.

## Statement

Under these hypotheses the trace of `B g 0 * Tlevel` is nonzero.

## Proof

`ordinaryTensorCalibrationTrace` proves the statement.
`adelicFinitePlaceExterior` writes `f` as the product of `loc vCusp` at the
component at `vCusp` and the exterior factor
`finitePlaceExteriorFactor K G vCusp S U loc`, which is invariant in the
component at `vCusp`. By `finitePlaceExteriorPositivity` and hypothesis 7
the exterior factor is real and nonnegative, and by hypotheses 7 and 8 it is
positive at `r`. `generalLinearSingleOrbitSmoothingTrace` at index zero,
with hypotheses 1 to 4, identifies the trace of `B g 0 * Tlevel` with the
single geometric term of `f` at `r` for every geometric measure package; the
ordinary norm-one automorphism is the identity (`normOneOne_eq_id`).
`generalLinearPositiveCalibration` then shows that this geometric term is
nonzero. Its proof, through `normOnePositiveCalibration`, factors the
geometric term of `f` at `r` as the product of three numbers: the total
mass of the measure on the rational centralizer quotient, the exterior
orbital integral of the positive-torus average of the exterior factor, and
the local orbital integral of `loc vCusp` at the component of `r`.

* The local orbital integral is nonzero by hypothesis 9.
* The total mass is finite by `generalLinearEllipticCentralizer`, which uses
  hypothesis 5, and a finite total mass of that measure is a nonzero real
  number (`covolume_ne_zero`).
* For the exterior orbital integral the proof uses the auxiliary tensor
  obtained from `f` by replacing `loc vCusp` with its squared modulus. Its
  real part is continuous and nonnegative. Since the orbital integral of
  `loc vCusp` is nonzero, `loc vCusp` is nonzero at some conjugate of the
  component of `r`; with the positivity of the exterior factor at `r`, the
  auxiliary tensor is positive at a positive-torus translate of a conjugate
  `z` of `r`. Its positive-torus average is then continuous with nonnegative
  real part and is positive at `z`, because the normalized Haar measure of
  the positive torus is positive on nonempty open sets. The orbital integral
  of this average at `r` therefore has positive real part, the orbital
  measure being positive on nonempty open sets and the orbit function being
  integrable by `generalLinearEllipticCentralizer`. The same factorization,
  applied to the auxiliary tensor, writes this orbital integral as the
  exterior orbital integral times the local orbital integral of the squared
  modulus; hence the exterior orbital integral is nonzero.

## Sources

The nonvanishing of the geometric side for a test with positive factors
outside the place under study is the choice of auxiliary functions in
Arthur–Clozel (1989), Ch. 1, §4, and Henniart–Lemaire (2011), I.6.8. The
smoothing weights and the level operator are internal to the fixed-level
form of that argument.
