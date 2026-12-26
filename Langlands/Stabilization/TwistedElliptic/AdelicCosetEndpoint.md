# The twisted endpoint of an adelic coset of the stable centralizer

`AdelicEndpointStatement` is the first part of the conclusion of
[`AdelicCosetStatement`](AdelicCosets.md). Let $G$ be connected reductive over
a number field $F$, $\theta$ an automorphism of $G$, $p\in G(F)$, and $I$ the
stable centralizer of $p\theta$, with inclusion `stableι hG θ p`.

For every adelic point `c : AdelicCoset (stableι hG θ p)` of $I\backslash G$
there is exactly one $\delta\in G(\mathbb A_F)$ with `c.HasEndpoint θ p δ`:
on every test scheme $U\to\operatorname{Spec}\mathbb A_F$ and every local
representative $x\in c(U)$, the pullback of $\delta$ to $U$ is
$x^{-1}p\,\theta(x)$. This is the element $x^{-1}p\theta(x)$ of
$G(\mathbb A_F)$ attached by Labesse (2004), V.2, p. 524, to an adelic point
of $I\backslash G$, defined even when the point has no representative in
$G(\mathbb A_F)$.

The statement is made for every $p$, not only quasi-semisimple ones: the
endpoint is well defined because $I$ is fixed by
$\operatorname{Int}(p)\circ\theta$, so $x^{-1}p\theta(x)$ does not change when
$x$ is replaced by $yx$ with $y\in I(U)$, and it then descends from a cover.

## Sources

* J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
  Jussieu 3 (2004), 473–530, V.2, p. 524.
