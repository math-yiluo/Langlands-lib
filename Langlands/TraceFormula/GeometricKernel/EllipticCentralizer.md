# Compact support modulo the rational twisted centralizer

For $H=G(\mathbb A)^1$ and $d\in G(F)$ let $\Lambda$ be its rational
twisted centralizer inside $H$. The definition `rationalStabilizer` takes
the intersection of the rational subgroup of $H$ with the twisted
centralizer in the ambient group restricted to $H$. It is discrete.
`rationalOrbitMap` sends $\Lambda x$ to $x^{-1}d\theta(x)$, and
`rationalOrbitMeasure` is the quotient of `Measure.haar` on $H$ by counting
measure on $\Lambda$.

## Support

Suppose `EllipticReduction θ s Ω` holds, with compact region $Y$ and finite
index set $S$, and $d\in s$. The cosets satisfying
$z x^{-1}d\theta(x)\in\Omega$ for some $z$ in the canonical split centre
lie in a common compact set. Indeed, for each $e\in S$ rationally twisted
conjugate to $d$, choose $g_e\in G(F)$ with $g_e^{-1}d\theta(g_e)=e$.
Reduction gives $p\in G(F)$ with $p^{-1}x\in Y$ and $p^{-1}d\theta(p)=e$.
Now $p g_e^{-1}\in\Lambda$, so the coset is represented in $g_e(Y\cap H)$.
The closedness of $H$ and finiteness of the union give `compact_cover`.
For compact $\Omega$ the inverse image under `rationalOrbitMap` is closed
and lies in this compact set by taking $z=1$, hence is compact.

## Integral

`rationalOrbitIntegral` integrates $\omega(x) f_1(x^{-1}d\theta(x))$ over
$\Lambda\backslash H$ with this quotient measure, where $f_1$ denotes the
central average. A character trivial on rational points makes the integrand
left $\Lambda$-invariant. For a continuous character and a continuous test
supported in compact $\Omega$, continuity follows from
`centralAverageStatement` and the quotient topology. Any nonzero value
requires a central translate meeting $\Omega$ by `orbitSummand_active`.
Thus the descended integrand has compact support and is integrable by local
finiteness of the quotient measure. The argument uses the rational
stabilizer throughout and requires no Haar measure on the adelic centralizer.
