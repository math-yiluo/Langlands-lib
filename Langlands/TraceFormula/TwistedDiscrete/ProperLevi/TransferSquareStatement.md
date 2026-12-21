# Transfer and change of parabolic

Let $P,P'$ be two presented parabolics with the same embedded Levi and
compatible parameter measures. Put $Q=u.P$, $Q'=u.P'$ with
$u=d\theta$, using rational transport and assuming compatibility also
for $Q,Q'$. Use the same $\omega,\xi$ and $\gamma=a\theta$ for both
transfers. The continuous character $\omega$ is trivial on $G(F)$ and
on both source invariance subgroups. The continuous twist $\xi$ is trivial on the
norm-one subgroup and satisfies $\xi(\operatorname{Ad}(u)z)=\xi(z)\omega(z)$
on the ambient positive split centre.

For four realized actions, let $T,T'$ be surjective linear isometries
realizing the pointwise transfers. Let $A$ and $B$ be surjective linear
isometries satisfying `IsStandardAtZero` from $P$ to $P'$ and $Q$ to $Q'$
respectively. The statement is the identity on the full discrete spaces

$$
T'(Ax)=B(Tx).
$$

The `IsStandardAtZero` predicates concern the untwisted inducing functions.
They test the values of regular expansions at zero, so no convergence of
the original intertwining integrals at zero is presupposed.

## Origin

This is the transport identity used in `weightedTrace_independent` of
`ProperLevi.Remainder` for the proper contribution in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
Its origin is change of variables under rational conjugation on the
radical quotient in the standard integral, followed by continuation.
The character remaining after the common twist is removed is trivial on
the radical of the new source parabolic, allowing it to pass outside the
integral. This module states the square independently of the cocycle law
for the return operators.
