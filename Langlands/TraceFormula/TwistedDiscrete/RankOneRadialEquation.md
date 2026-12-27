# A rank-one trace criterion from the radial equation

`HasRankOneRadialEquation` packages the analytic input for one eigenrow of
spectral parameter $s$. The parameter $t$ follows the affine line of fundamental
weights determined by $T_0,v$. For $t>0$ the normalized constant term, including
the square root of the boundary density, must agree almost everywhere with the
boundary restriction of an inducing form $u(t)$. The exceptional set may depend
on $t$. The forms have common finite level. Their values on the adelic group
are exponential polynomials in $t$ with common distinct rates and degree bound.

`inducingForms` is the submodule of square-integrable induced forms.
`inducingEllipticOperator` applies the enveloping algebra action to each infinite
slice, giving a linear map from this submodule to all complex functions on the
group. For the norm-one frame the required equation is
$A u(t)(g)=s u(t)(g)+\partial_t^2u(t)(g)$ for each $g$ and all sufficiently
large $t$ depending on $g$. At almost every boundary point both the positive ray
and the reversed ray weighted by $\exp(-d_0 t)$ must belong to $L^2$.

This is an internal reduction of `RankOneRadialModes`. The proof of
`HasRankOneRadialEquation.radialModes` uses finite samples as in
`RadialFamilyEquation` to recover coefficients inside the span of the forms
$u(t)$, which also preserves the level. It applies the coefficient recurrence
to produce chains of inducing forms and uses `InducedRadialForms` to realize
them as Hilbert space sections under `InducedFormSmoothStatement`.
`RadialExpansionBounds` restricts the boundary expansion to the finite strip
$0<\operatorname{Re}r<d_0$ for rates written as $\exp(-rt)$. This restriction
only concerns the boundary values and requires no vanishing assertion on the
entire group.

`canonicalTraceClass_of_rankOneRadialEquation` uses `inducedRealization` at the
trivial character to obtain the action and applies the rank-one mode criterion.
It assumes the simple root singleton, an adapted frame, the smoothness statement
and the radial input for all the indicated residual eigenrows. The line and the
bound $d_0$ must be common at fixed level. Existence of these families for
arbitrary eigenrows is outside this reduction.
