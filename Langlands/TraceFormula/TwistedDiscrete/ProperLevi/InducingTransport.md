# Rational transport between inducing parabolics

Let $X$ and $Y$ present $P=MU_P$ and $Q=MU_Q$ with common induction data.
`X.Transport Y τ` specifies a number-field automorphism of the group
scheme inducing $\tau$ on adelic points, together with isomorphisms
$P\to Q$, $M\to M$ and $U_P\to U_Q$ commuting with the inclusion maps.
Thus the parabolic and its factors travel in the forward direction.
The field `compatible` is `Y.Compatible X`, in the direction of the return
operator. It identifies the embedded Levi and the parameter measures
for the identity on that Levi. The given automorphism may act nontrivially
on $M$. It need not fix the compact subgroup used to define induction.

For an ambient unitary character $\chi$,
`InducingParabolic.transportSection τ χ v` is the function

$$
g\longmapsto \chi(\tau^{-1}g)v(\tau^{-1}g).
$$

This formula is defined for arbitrary functions. No invariance or
integrability is built into it.

## Origin

These definitions express the change of parabolic $Q=u.P$ of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`)
in the scheme presentations used by `InducingParabolic` and
`StandardAtZero`. At $\gamma=u$, take $\tau=\operatorname{Ad}(u)$.
Removing a common twist $\xi$ from the evaluated functions replaces
$\omega$ by $\chi=\omega\xi/(\xi\circ\tau)$ on the source.
