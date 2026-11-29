# Nonzero calibration traces for regular elliptic rational classes of GL_n

## Setting

Let `K` be a number field, `n` a natural number, `v` a finite place of `K`,
and `GLₙ` the general linear group scheme over `K`, with adelic points `A`,
norm-one subgroup `H` and local points `M = GLₙ(K_v)`. The statement
`GeneralLinearPositiveCalibrationStatement K n v torus inc injective index
iso central` takes as parameters a commutative group scheme `torus` with a
central homomorphism `inc : torus → GLₙ` whose restriction of rational
characters is injective with image of finite index, and an isomorphism of
`torus` with a split torus on a finite index type. These determine `H`, the
normalized Haar measure on the positive points of the torus, the positive
average `normOnePositiveAverage` of a function on `A`, and the splitting
`normOneFinitePlaceDecomposition` of `H` as the product of `M` and the
kernel of the projection to `M`.

The statement quantifies over

* a Borel structure on `M`, and the hypothesis that the Haar measure
  `μH = Measure.haar` of `H` is right invariant;
* a rational norm-one point `r` whose matrix component at `v` is regular
  elliptic; `localElement` denotes the `M`-component of `r` under the
  splitting, and `Cv` its centralizer in `M`;
* a Haar measure `μv` on `M`, a right-invariant measure `μCv` on `Cv` that
  is finite on compact sets and positive on nonempty open sets, and a
  measure `νv` on the quotient by `Cv` compatible with them
  (`QuotientIntegration.IsCompatible`);
* a continuous compactly supported function `f` on `A`, a continuous
  function `fv` on `M` and a function `fw` on `A` with
  `f(z) = fv(z_v) · fw(z)` for all `z`, where `fw` is invariant under right
  multiplication by the image of `M` in `A`;
* the hypotheses `Re fw ≥ 0` on `A`, `Re fw > 0` at some translate of `r` by
  a positive point of the torus, and that the orbital integral of `fv` at
  `localElement` for `νv` is nonzero;
* a complex number `trace` such that, for every package `d` of geometric
  measures at `r` (`TwistedGeometricMeasures`, for the identity
  automorphism: a measure on the centralizer of `r` in `H` and compatible
  measures on the two quotients), `trace = d.term(f¹)`, the covolume of the
  rational centralizer times the orbital integral at `r` of the positive
  average `f¹` of `f`.

Centralizers and orbital integrals are the twisted ones of
`Langlands.TraceFormula.TwistedOrbital` for the identity automorphism of
`GLₙ`, globally and at `v`.

## Statement

Under these hypotheses, `trace ≠ 0`.

## Proof

`generalLinearPositiveCalibration` proves the statement from
`normOnePositiveCalibration`, the corresponding result for a connected
reductive group scheme and an automorphism, whose remaining premises are
discharged as follows. The norm-one action of the identity automorphism is
the identity (`adelicAut_one_apply`). The centralizer of `r` in `H` is
commutative by `generalLinearRegularCentralizerCommutative`. Replacing `fv`
by its squared absolute value replaces `f` by `conj(fv(z_v)) · f(z)`, again
continuous with compact support; its positive average is the continuous
compactly supported function `globalizationNormOneAverage`. Since `r` is
elliptic at `v`, `generalLinearEllipticCentralizer` gives, for every
package of geometric measures, finiteness of the covolume of the rational
centralizer and integrability of the orbit function of that average.
These are the two analytic premises of `normOnePositiveCalibration`.

## Use

In a simple trace formula whose geometric side is a single orbital term,
the statement shows that the trace of a test function with a positive
exterior factor is nonzero. It replaces an explicit evaluation of the
global constant in the comparison of Arthur–Clozel (1989), Ch. 1, §4, and
is an internal result with no direct counterpart there.
