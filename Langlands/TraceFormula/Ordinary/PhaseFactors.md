# Using the quotient of opposite normalizing factors

The product of rank-one factors in Arthur, *Canonical normalization of
weighted characters*, §2, pp. 4–7, and the comparison following (3.14)
in *A stable trace formula I. General expansions*, §3, lead to a local
criterion for estimating a chamber weight.

`ChamberSplitting.PhaseFactors` uses two scalar functions \(q_+,q_-\)
per root, in the same signed coordinate. Both must be analytic and
nonzero at each retained center \(b\). In a neighborhood of each such
center assume
\[
   q_-(v)/q_+(v)=c\,g(v)
\]
for a nonzero constant that can depend on the center. For each root the
same \(g\) must have `PhaseRay` estimates along \(b+td\) for every
fixed slope \(d\), over the whole parameter space.

`shifts` divides each factor by its value at the center and uses
constant shifts equal to one off the retained set. On that set `fixed`
identifies the resulting chamber family with `fixedRatios`. The quotient
of the two shifts is \(g(b)^{-1}g(b+td)\), since \(c\) cancels. In
`rayFactors` the slope is half the evaluation of the extended ray
direction on the restricted root. `PhaseRay.onSet` extends the phase
by one across the complementary measurable set using two applications
of `RayControl.cut`.

Finally `controlled` applies `RayFactors.controlled` to a smooth chamber
family vanishing off the retained set. On the set, its chamber germs
along the chosen ray must equal `fixedRatios` times observations of finite
matrix ratios. The resulting induced scalar is measurable and
polynomially bounded as expressed by `ControlledScalar`. No estimate on
the reciprocal of either individual factor near excluded centers is used.
