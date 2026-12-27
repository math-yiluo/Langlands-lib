# Extension of the norm-one action by a central character

To compare global actions with those on the local height domain for
Arthur, *A stable trace formula I*, §1, p. 14 and §3, pp. 48–49, consider
the norm-one group $H$, the central subgroup $Z$ and the given character
$\zeta$. Let $\rho$ be a representation of $H$ on a complex normed space
such that $Z\cap H$ acts by the restriction of $\zeta$.

`combine` is the continuous homomorphism $(z,x)\mapsto zx$ from $Z\times H$
onto the global height domain. Centrality gives multiplicativity, and
`mem_domain` supplies surjectivity by correcting the height with a central
element. In the product action $(z,x)\mapsto\zeta(z)\rho(x)$ the kernel
of `combine` acts trivially, since there $x=z^{-1}\in Z\cap H$. Pulling
back along a set-theoretic section thus defines a homomorphism on the
height domain. The proof of `descend_hom` checks this by multiplying
two lifts of the same point by one another's inverse.

The resulting `extendAction` agrees with $\rho$ on $H$ and acts by
$\zeta$ on $Z$. It preserves norms if $\rho$ does, since $\zeta$ is
circle-valued. For a group scheme locally of finite type and closed
height domain, the open mapping theorem applies to `combine` because
$Z$ and $H$ are locally compact and second countable. Continuity of
each orbit map then follows from continuity after composition with
`combine`, using continuity of the original orbit maps and of $\zeta$.
