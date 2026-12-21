# The proper Levi transfer on the completed discrete spaces

Write $P=MU_P$, $Q=u.P$, $u=d\theta$, $\gamma=a\theta$ and
$\tau=\operatorname{Ad}(u)$. The two parabolics are presented over a
number field by $X,Y$ with `X.Transport Y τ`. In particular the full
adjoint action is rational and respects the Levi and radicals. The
statement works whenever this transport exists. It does not use the
regularity determinant or rationality of $d$ separately, since these
restrict the indices of the discrete sum.

Put $\Gamma=U_P(\mathbb A_F)M(F)$, allowing an equal presentation of
this subgroup. The two circle-valued characters $\omega,\xi$ are
continuous. The character $\omega$ is trivial on $G(F)$ and on $\Gamma$.
The twist $\xi$ is trivial on the norm-one subgroup of $G(\mathbb A_F)$. Assume
$\xi(\tau z)=\xi(z)\omega(z)$ on the canonical positive split centre
of $G$.

The assertion gives realized actions on `X.Space` and `Y.Space` with
subgroups $\Gamma$ and $\tau\Gamma$. These are the actual weighted
`inducedHilbertSpace` spaces for all discrete inducing forms, including
residual data. The actions include the common twist $\xi$. Their
`RealizedAction` structures give the untwisted right action, invariant
dense domain, injective evaluation with split transformation law, and
orbit measurability. For **any** two such models the assertion gives
surjective linear isometries $T_a$ for all $a$. On the dense domain each
maps to the target domain, with evaluated function

$$
(T_a f)(g)=\omega(\theta^{-1}(d^{-1}ga)) f(\theta^{-1}(d^{-1}ga)).
$$

Each is unique with this property, and $T_a$ is $T_d$ followed by the
twisted target action of $ad^{-1}$. The quantifier over models permits
a common source for different normalizing elements. The conclusion has
the form `RealizesTransfer` used by `ProperTerms`.

## Origin and normalization

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`)
gives the pointwise formula. The half modulus is absorbed into the
inducing functions. At $a=d$, taking $f=\xi v$ and removing the target
factor $\xi$ leaves `transportSection` for
$\chi=\omega\xi/(\xi\circ\tau)$. This character is trivial on $G(F)$
by rationality of $\tau$ and the product formula, and on $A_G$ by the
assumed relation between $\xi$ and $\omega$. The character comparison on $A_M$
then gives the correct normalized central law. The weighted Iwasawa
model implements the compact and Levi integration in the erratum to
p. 93 of Labesse and Waldspurger, *La formule des traces tordue d'après
le Friday Morning Seminar* (`labesse-waldspurger-2012-friday-morning-seminar`,
`1204.2888.tex`, chapter `Erratum`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`).
This module formulates the result without proving it.
