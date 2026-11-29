# Calibration at one place using cuspidal smoothing traces

## Setting

`CalibratedSingleOrbitSmoothingTraceStatement` concerns a finite extension
`L/K` of number fields with a `K`-automorphism `σ` of `L` such that
`IsCyclicAlgebra σ l`, the general linear group scheme `GLₙ` over `K` and its
Weil restriction `Wₙ = weilGroup K L GLₙ` with the automorphism
`τ = unitGaloisAut K L GLₙ σ`. The group data are the following.

* `ParabolicDynamicStatement` holds and both `GLₙ` and `Wₙ` are connected
  reductive.
* A commutative group scheme `T`, isomorphic to a split torus, maps to both
  groups by central morphisms `iG`, `iW` whose character restrictions are
  injective with finite-index image, and `τ` fixes `iW`.
* The Haar measures of the two norm-one subgroups are right invariant.
* The adelic twist `Θ = adelicAut K τ` preserves the positive rational
  subgroup, the Haar measure of the quotient by it, and the ambient Haar
  measure of the adelic points of `Wₙ`.
* On each side the ambient Haar measure is the product of a Haar measure on
  the infinite adelic group and one on the finite adelic group.

The tests on each side are built from a continuous compactly supported
archimedean function (`aG`, `aW`), a compact open subgroup of the finite
adelic group (`VG`, `VW`) with normalized indicator `qG`, `qW`, and two
finite tests `gG j`, `gW j` indexed by `j : Bool`, bi-invariant under the
level. Write `adelicSmoothingWeight … g k` for the adelic function whose
archimedean factor is the convolution of `k + 1` copies of the archimedean
function and whose finite factor is `g`. The hypotheses on the tests are:

* the level operators `TG = BG qG 0` and `TW = BW qW 0`, the cuspidal
  smoothing actions of the weights of `(qG, 0)` and `(qW, 0)`, are trace
  class, and the weight of `(qW, 0)` is invariant under `Θ`;
* for both `j`, the weights of `(gG j, 0)` and `(gW j, 0)` have vanishing
  integrals over the unipotent radicals of all proper rational parabolic
  subgroups;
* for both `j`, the weight `fG j` of `(gG j, 1)` is supported on points
  whose component at a finite place `vEll` of `K` is regular elliptic, and
  the weight `fW j` of `(gW j, 1)` is supported on points `g` such that the
  component at a finite place `wEll` of `L` of the norm
  `g · Θ(g) ⋯ Θ^(l-1)(g)`, read in `GL_n` over the adeles of `L`, is regular
  elliptic;
* there are rational norm-one points `rG`, `rW` such that the positive-torus
  average of `fG j` has nonzero values only on the rational conjugacy class
  of `rG`, and that of `fW j` only on the rational twisted conjugacy class
  of `rW`;
* the centralizer of `rG` and the twisted centralizer of `rW` in the
  norm-one groups are commutative.

At a finite place `v` of `K`, let `γv` and `δv` be the components at `v` of
`rG` and `rW` (the first coordinates of `normOneFinitePlaceDecomposition`),
with their centralizer and twisted centralizer in the local groups. A
compatible measure package (`IsCompatible`) of a Haar measure, a
right-invariant measure on the centralizer and a quotient measure is given
on each side. The weights factor as restricted adelic tensors
(`IsAdelicFactorization`) over a finite set `S` of places containing `v`,
with local factors `locG j`, `locW j` such that `locG true = locG false` and
`locW true = locW false` at all places of `S` other than `v`.

## Statement

Assume there is a scalar `c ≠ 0` such that, for both `j`, the trace of the
compression to the cuspidal space of `Wₙ` of the twisted action of the
weight of `(gW j, 0)`, composed with `TW`, equals `c` times the trace of
`BG (gG j) 0 * TG`; and assume that `BG (gG false) 0 * TG` has nonzero
trace. If the local orbital integrals of the pair indexed by `false` agree,

`twistedOrbitalIntegral θvW δv νvW (locW false v) = twistedOrbitalIntegral θvG γv νvG (locG false v)`,

then the same equality holds for the pair indexed by `true`. On the side of
`GLₙ` the automorphism `θvG` is induced by the identity, so its orbital
integral is the ordinary one.

## Proof

`calibratedSingleOrbitSmoothingTrace` applies
`generalLinearSingleOrbitSmoothingTrace` and
`generalLinearSingleOrbitTwistedSmoothingTrace` at index zero: each of the
four traces is the single geometric term at `rG`, respectively `rW`, for the
weight with two archimedean factors. On the ordinary side the norm-one
automorphism of the identity is rewritten to the identity homomorphism,
while the induced local automorphisms stay in the measure packages. The
first coordinates of the finite-place decompositions are the finite-place
projections. The two formulas are the trace identities required by
`calibratedAdelicTensorTrace`, which splits the tensors at `v` and compares
the two pairs with the same exterior factors.

## Sources

The module combines the isolated geometric term of the simple trace formula
with the replacement of the test at one place in Henniart–Lemaire (2011),
I.6.8–I.6.9. The smoothing weights and the level operators are internal to
the fixed-level form of that argument.
