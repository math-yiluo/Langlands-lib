# Right translations and the standard global operator at zero

`StandardAtZeroActionStatement` states equivariance on the completed
spaces of `InducingParabolic`. Let $X,Y$ be compatible presentations of
parabolics with the same embedded Levi. The hypotheses on the actions are
strong continuity of their orbits, preservation of norms and agreement
with $v(g)\mapsto v(gy)$ on the classes of square-integrable inducing
forms. The agreement is tested using `Represents` in each presentation's
own weighted restriction measure. It does not require the right translate
to be compact finite. The half modulus is already in the inducing form.
Both cuspidal and residual inducing forms are allowed.

For any unitary $T$ agreeing with the regular expansions of $M_{Y|X}$ at
zero, the assertion is
$$
 T\rho_X(y)h=\rho_Y(y)Th
$$
for every $y$ and every $h$ in the completed source. This is the
`IsIntertwiner` of `ProperLevi.Operator`. The same assertion holds for
`characterTwist` of both actions by a common $\xi:G(\mathbb A)\to S^1$.
Continuity of $\xi$ is unnecessary for this equality since its value acts
as the same scalar on both sides. The auxiliary character here differs in
role from the character in the twisted transfer.

## Mathematical basis

This comparison spells out the action required of the factor
$M_{P\mid u.P}(0)$ in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The source is $X=u.P$ and the target is $Y=P$. See
[the zero-parameter statement](StandardAtZero.md) for the conventions
and the separate existence and uniqueness assertion.

The formulation on completions is derived from the Library's finite
expansion and convolution comparisons. The identity in
`continuedIntertwining_integral_translate` specializes to convolution at
zero. `NormalizedConvolutionFiniteSpanStatement` gives finite expansions
for the left-finite tests used there. Strong continuity makes separation
by `AdelicGroupPoints.eq_zero_of_forall_leftFiniteTestFunction` applicable
to the matrix coefficients. This route avoids inferring translation
invariance of the space of compact-finite forms. The common scalar twist
uses complex linearity alone.
