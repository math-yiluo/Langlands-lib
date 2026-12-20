# The two proper operators in degree two

`GLTwoStandardStatement` asserts that [the measured pair of opposite
Borels](GLTwoBorels.md) exists and that every such pair admits the
following simultaneous construction over $\mathbb Q$. Write $X$ for the
upper Borel and $Y$ for the lower Borel. There is a single unitary
$$
 I = M_{X\mid Y}(0) : H_Y \longrightarrow H_X
$$
with regular expansions on every square-integrable inducing form, unique
among bounded maps agreeing with the expansions at zero. Its adjoint is
its inverse and agrees with the reverse standard family at zero.

There is a common right action on $H_X$, with a common realization on
$M(\mathbb Q)U_X(\mathbb A)\backslash G(\mathbb A)$, for two cases of
`HasStandardTwist`. In both, $w$ is the rational permutation matrix
embedded into the adelic group. The first uses the identity automorphism
and the second uses the pinned inverse transpose $\theta$. Thus the
normalizing elements are $w$ and $w\theta$. The character $\omega$ in
the transfer and the common scalar twist $\xi$ of the representations
are both trivial. This concrete choice permits both examples on the
same upper model.

In each case the assertion supplies a right action on $H_Y$, an evaluated
model for the transported subgroup, and unitary transfers $T_a$ realizing
$\gamma_\omega$ at every $a$. The standard operator $I$ intertwines the
right actions, including the presentation by `characterTwist` used for
the evaluations. For either automorphism $\sigma$ the composite $I T_a$
has twisted covariance for $\operatorname{Ad}(a)\circ\sigma$. The
assertion concerns these operators and their actions, independently of
any trace or selected subspace.

## Origin

This is the operator of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
specialized to the two geometric exchanges. The assertions combine the
[standard family at zero](StandardAtZero.md) and its [action
comparison](StandardAtZeroAction.md) with the realized transfer and
`twistCovariant_trans` in [Operator](Operator.md). Neither the transfer
nor the standard operator is an input to the statement.
