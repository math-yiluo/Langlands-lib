# Realized proper terms from geometric transport

`RealizedStandardTermsStatement` starts with `StandardTermsGeometry`.
For each proper Levi it includes a parabolic $P$ with that rational Levi
image and that unipotent adelic image. For each regular class it includes
a parabolic $Q$ and `Transport` along the chosen $u=d\theta$. In
particular, $Q$ and $P$ have the same embedded Levi and compatible
parameter measures for $M_{P\mid Q}(0)$. Each presentation carries its
own compatible Iwasawa measure and normalized cutoff.

The two continuous unitary characters satisfy the following conditions.

* $\omega$ is trivial on $G(F)$ and on each $M(F)U_P(\mathbb A_F)$
  for the given number field $F$.
* $\xi$ is trivial on $G(\mathbb A_F)^1$, and on the canonical split
  centre subgroup one has $\xi(\operatorname{Ad}(u)z)=\xi(z)\omega(z)$.

The assertion supplies all the actions, evaluated models and operators.
The source action for each Levi is chosen once, even when the set of
regular classes is empty. The target action for a class is realized on
the quotient by the transported subgroup. `Conjugate` identifies the
transported unipotent group. The unitary transfers are given for every
$a\theta$. The standard unitary back to the original parabolic is
independent of $a$, the selection and the measure for integrating tests.
These choices give actual `ProperTerms` via `StandardTermsGeometry.data`
and [the assembly](StandardTerms.md). Their `intertwiningOp` agrees with
the regular expansions on all square-integrable inducing forms at zero,
and their `twistOp` is covariant for $\operatorname{Ad}(a\theta)$ with
character $\omega$.

## Mathematical basis and scope

The formulation combines the section model of `InducedSectionModel`,
the geometric maps of `InducingTransport`, the right action and transfer
conclusions with the two fields of `StandardTermsStatement`. The
unipotent identification is the image of the radical diagram on adelic
points. Triviality of $\xi$ on the evaluating subgroup uses the product
formula and the vanishing of character heights on unipotent elements.
For $\tau=\operatorname{Ad}(u\theta)$, rationality of $\tau$ and
triviality of $\omega$ on $G(F)$ ensure that the correcting character
$\omega\xi/(\xi\circ\tau)$ is trivial on $G(F)$ as well.
`ProperTerms.twistCovariant_twistOp` gives covariance from realization and
intertwining. These are the Hilbert space data for the product in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The assertion does not enumerate rational Levi subgroups, choose the
spectral selection or establish trace estimates.
