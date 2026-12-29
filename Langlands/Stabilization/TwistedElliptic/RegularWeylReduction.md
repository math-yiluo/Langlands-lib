# Realizing Weyl twists using a fixed conjugate

`regularWeylReduction` proves `RegularWeylReductionStatement`. Apply
`WeylSteinberg.fixed_conjugate` to the regular class furnished by
`RegularWeylTwistStatement`. Write $g$ for the conjugator making $gzg^{-1}$
Galois fixed and $n$ for a prescribed conjugator from $\sigma z$ to $z$.

Both $g^{-1}\sigma(g)$ and $n$ carry $\sigma z$ to $z$, so
$t=g^{-1}\sigma(g)n^{-1}$ commutes with $z$. The image $p(t)$ therefore
lies in $S$. By `weylProperties` with the orbit properties from
`endoscopicRoots`, this means $p(t)$ carries $S$ to itself acting trivially
on the quotient torus. Compose with the prescribed action of $p(n)$ using
`Carries.trans`. The product $p(t)p(n)$ is $p(g)^{-1}\sigma(p(g))$ by
Galois equivariance, so the twist-fixed point $p(g)$ realizes precisely
the required discrepancy.
