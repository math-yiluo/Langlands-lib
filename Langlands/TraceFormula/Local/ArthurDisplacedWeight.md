# The weight after displacement

For a Jordan decomposition $\gamma=u\eta$, let $t$ be a parameter of the
central perturbation torus and let $Q$ supply the rank-one data. Write
$r_M^L(t)$ for `leviCorrection` applied to `X.arthurFamily Q t` at the
larger Levi space $L$. The factor common to the summands in the integrand
of `arthurSum` leaves the complex weight

$$
  W(t,g) = \sum_{L\in\mathcal L(M)} r_M^L(t)\,v_L(g).
$$

`ArthurData.correctedWeight` is this finite sum, with $v_L$ given by
`X.weight L`. The discriminant, twisting character and test function all
stay outside $W$.

Let $K$ be the rational points of the neutral ambient centralizer of
$\eta$. Take $U$ to be the intersection in $K$ with the radical of the
base parabolic chart, and let $b$ be the chart image of `X.cen t`.
For $x\in U$ and $r,y\in G(F)$, `ArthurData.displacedWeight` gives

$$
 W(t,n y),\qquad b(r x)=n^{-1}(b r)n,\qquad n\in U.
$$

Here the equation is in $G(F)$. `ArthurRho.conjugator` uses the image of
$U$ in $G(F)$ and chooses a solution when one exists, defaulting to $1$
otherwise. In the descent calculation $r$ is a conjugate of the embedded
unipotent part and $y$ is an outer translate. The definition itself allows
arbitrary $r$ and makes no claim of solvability or uniqueness.

The construction collects the weights in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2, pp. 185–186,
formula (2), before integration. Substitution of the conjugator is the
change of variables in Arthur, *The local behaviour of weighted orbital
integrals*, §3 (3.2) and §6, pp. 251–252, following (6.2). The subgroup
inside $K$ keeps the displacement in the centralizer of $\eta$.
