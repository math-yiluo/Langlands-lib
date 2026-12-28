# Absolute convergence on a split torus orbit

For the diagonal Levi of split $\mathrm{SL}_2$, the unitary twists of a
Hecke character are parametrized by real powers $|\cdot|^{it}$. The
outside coefficient on that orbit is the one constructed in
`OutsideSplitClass` from Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10). Here the weighted bound is paired with an
actual smooth compactly supported test on the full adelic torus.

`exponents` specializes `splitTorus.characterLatticeEquiv` to one
coordinate. Its inverse sends the constant exponent one to `generator`,
the projection onto that coordinate. Each rational character is its
exponent times the generator. This makes evaluation there bijective on
the real character dual, with inverse obtained by multiplying the input
by the exponent. The continuous linear equivalence `heightChart` sends
`characterLog` to the real logarithm of the full idèle norm, since
character evaluation at the projection is the adelic coordinate map.

`onAdeles_twist` computes the phase at $t$. With the Fourier convention
$e^{-2\pi i H(g)p}$, the required `frequency` is $p=-t/(2\pi)$.
Consequently the scalar integral

$$
\operatorname{testTransform}(\chi,f,t)=
\int f(g)\chi(g)|g|^{it}\,dg
$$

is `heightPairing` at this frequency. Here $dg$ is the chosen adelic Haar
measure. The inequality $1+|t|\le 2\pi(1+|p|)$ permits the use of the
decay bound in `OutsideHeightDecay`.

For a main discrete constituent, the character in `OutsideSplitDiscrete`
is continuous and unitary. It factors through the norm-one projection,
which kills the canonical positive centre by the product decomposition
(`toCenter_one`). This proves `bounded_discreteCharacter`.

Let $\pi$ lie in the support of a discrete component and let $q$ realize
its selected label outside the exceptional set. `integrable_of_support`
uses `occurs_main` and `estimate_of_support` to obtain absolute
integrability of the product of `axisOutside` on the translated family
$q_t$ with `testTransform` for the discrete character of $\pi$. This holds
on each Levi quotient for any additive Haar measure. The result is for
one constituent and a test on the torus. It makes no summability claim
over different constituents and does not identify the torus test with a
weighted character of the ambient group.
