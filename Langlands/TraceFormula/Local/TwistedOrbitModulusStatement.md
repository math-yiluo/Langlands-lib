# Character moduli in a twisted rational orbit

`TwistedOrbitModulusStatement` concerns a connected reductive group $G$ over a
nonarchimedean local field $F$. The affine and locally finite type hypotheses
supply the rational point topology. An automorphism $\theta$ of $G$ has finite
geometric outer order, so some positive power is inner over an algebraic
closure. Put $\sigma=\theta(F)$ and take any $p\in G(F)$. The represented
smooth affine centralizer in `PointCentralizer θ p` is the fixed group of
$\operatorname{Int}(p)\circ\theta$. Write $H$ for the image in $G(F)$ of
the rational points of its identity component.

Let $\omega:G(F)\to\mathbb C^\times$ be a character with continuous complex
values, trivial on $H$. Write $y=x^{-1}p\sigma(x)$. The proposition asserts
that there exist a positive integer $k$ and a continuous character $\xi$ on
$G(F)$ with values in $\mathbb C^\times$ such that for every $x\in G(F)$,

$$
    |\omega(x)|^k=\left|\frac{\xi(p)}{\xi(y)}\right|.
$$

It also asserts that for every compact $S\subseteq G(F)$ there is a real
constant $b$ bounding $|\omega(x)|$ for all representatives $x$ with $y\in S$.
There is no semisimplicity condition on $p$ and no characteristic zero
hypothesis beyond the stated smooth affine model and group assumptions.

## Origin and application

This is an internal extension of the character estimate used in the
first case of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.1.1–2, printed pp. 184–186. In the unitary setting
of II.1.1 the bound is immediate with $b=1$. For continuous characters the
idea is to take a product of twists of $\omega$ through one period on the
split component. Its logarithmic modulus vanishes by real character descent
and finite index. Products over initial segments then give the ratio above.

In `ParabolicHeights.equisingularJ` the character factor is part of
`weightedOrbit`. If the character fails the kernel condition, that function
is zero by definition. Otherwise the estimate applies to the compact support
of a test function. It imposes no restriction on how much quotient measure
lies over that compact set. Finiteness of this measure is a separate issue.
