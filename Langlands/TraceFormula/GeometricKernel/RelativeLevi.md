# Levi coordinates for relative integrals

Let $P=MN$ be a member of a standard parabolic family, $B$ its relative
positive split subgroup and $K$ the chosen Iwasawa compact. The map
`LeviCoordinates.point` sends $((n,(a,m)),k)$ to $n a m k$ in the
ambient adelic group. Here $m$ belongs to $M(\mathbb A)^1$ and the
inclusions into $G(\mathbb A)$ are those in `point_eq`.

The internal choice `splitMeasure` takes the Haar measure $da$ provided
by `StandardParabolicFamily.relativeCorootIwasawaMeasure`. It is fixed
independently of test function, translation and truncation parameter. The
normalizing constant relative to volume in coroot coordinates is positive.
The corresponding `productMeasure` is `characteristicShellCoordinateMeasure`
with normalized unipotent Haar measure. It uses the following four factors.

* The unipotent measure is restricted to a fundamental domain for $N(F)$.
* The split measure carries the density `relativePositiveDensity`.
* The intrinsic norm-one Levi Haar measure is restricted to a fundamental
  domain for $M(F)$.
* The compact measure is Haar probability.

`splitMeasure_spec` gives the measure-preserving map from these coordinates
to $P(F)\backslash G(\mathbb A)^1$. For a measurable left $P(F)$-invariant
function, `integrable_iff_and_integral_eq` proves equivalence of absolute
integrability and equality of the integrals. The argument descends the
function measurably, identifies its pullback pointwise by invariance and
applies the measure-preserving identity. This uses the same coordinates as
`StandardParabolicFamily.integral_parabolicQuotient_eq_shellCoordinates`.
The reverse implication for integrability follows from measurability of
the descended function. The integral identity by itself uses the Bochner
convention for a nonintegrable function.

For a twisted orbit index $J$, `Adelic.connectedIndex` selects the union of
its simple root orbits in the underlying connected group.
`Adelic.parabolicNormOne_eq` identifies the rational parabolic subgroup
used in truncation with the image of the rational norm-one subgroup of
the corresponding family member. Both inclusions follow by writing a
rational point as the image of a point over the base field.
`Adelic.relativeIntegrand_levi` applies the coordinate comparison to the
Gamma-weighted relative kernel. Its hypotheses on transport, character,
test function and summation set give measurability and invariance by
`GeometricKernel.RelativeIntegral` and `GeometricKernel.RelativeDiagonal`.
It reduces absolute integrability to the product measure and retains the
unipotent integration and the split density explicitly.
