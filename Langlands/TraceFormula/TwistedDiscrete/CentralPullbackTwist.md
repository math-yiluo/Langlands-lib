# The central-quotient pullback as a unitary twist

`Langlands.TraceFormula.TwistedDiscrete.centralPullbackTwist` proves
[`CentralPullbackTwistStatement`](SpecializationStatement.md#centralpullbacktwiststatement).
For any unitary families $R,T$ satisfying `Realizes D S ν R T`, the operator
$U_d=T_d(1)$ determines the whole family $T_d$ and satisfies twisted covariance
on $L^2(Q,\nu)$.

Under the continuity, measurability and invariance hypotheses of the statement,
apply [`unitaryAction`](../../Endoscopy/CentralPullbackAction.md) to the given
realization. Its laws $R(1)v=v$ and $R(xy)v=R(x)R(y)v$ supply the witnesses
`h1` and `hmul` for `representationOfUnitaryFamily`. Its twisted action law is

$$T_d(xb\theta(y))v=\omega(y)R(x)T_d(b)R(y)v.$$

This is the central-quotient form of the identity for $x\gamma y$ in
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1203–1204, especially p. 1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

Set $(x,b,y)=(a,1,1)$. Since $\theta(1)=1$, $\omega(1)=1$ and $R(1)v=v$,
we obtain $T_d(a)v=R(a)U_dv$. Now apply this factorization at $a=\theta(y)$
and use the twisted action law with $x=b=1$ to get

$$R(\theta(y))U_dv=T_d(\theta(y))v=\omega(y)U_dR(y)v.$$

By `representationOfUnitaryFamily_apply` the representation acts by $R$ on
each vector, so this is exactly [`TwistCovariant`](Basic.md#definitions) for
$U_d$ and the underlying group automorphism `D.θ.toMulEquiv`.
