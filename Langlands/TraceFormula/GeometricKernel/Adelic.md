# Geometric kernels on the adelic group

Let $G$ be a connected reductive group over a number field $F$, affine
and locally of finite type. Write $A=G(\mathbb A_F)$ and $\Gamma$ for its
rational subgroup. In the chart $g\mapsto g\delta_0$ of a rational twisted
space, let $\theta$ be the automorphism induced by $\delta_0$. A test on
the space is written as a function $f$ on $A$ by this chart. We use the
same convention for a subset $s$ of the space. For example, $s$ can be
the whole space or select rational points with a specified conjugacy class
of quasi-semisimple parts. The untwisted kernel with trivial character
uses $\theta=1$ and $\omega=1$.

For a set $J$ of roots use the standard parabolic, Levi and radical
attached to the torus inclusion and cocharacter. `parabolic` and `levi`
are the images of rational points inside $A$. `unipotent` is the group
$N_J(\mathbb A_F)$ of the represented radical, with rational subgroup
`lattice`. The two measures in `kernel` and `unfolded` come from
`Global.AdelicSubgroupHaarMeasure`. They are the normalized rational
quotient measure and the corresponding Haar measure, respectively.
`average` uses `RestrictionSplitCentre.positiveCentreHaarMeasure` on
the full positive split centre $\mathfrak A_G$.

In these coordinates the term indexed by $d\in P_J(F)\cap s$ in the
integral over $N_J(F)\backslash N_J(\mathbb A_F)$ is
$$
\omega(y) f^1(x^{-1}d\theta(ny)),\qquad
f^1(g)=\int_{\mathfrak A_G} f(zg)\,dz .
$$
Here $d\delta_0ny=d\theta(ny)\delta_0$ explains the argument of $f^1$.
The full Levi expression `unfolded` integrates over $N_J(\mathbb A_F)$
with summands $\omega(y)f^1(x^{-1}n^{-1}m\theta(y))$ for $m\in M_J(F)$.

For `diagonal`, use a maximal split torus, relative reflection data,
an action `b` on the based roots, an Iwasawa compact and a bijective
restriction of character parameters. Sum over subsets $I$ of the orbits
of `b.perm`, with $J$ their union and sign $(-1)^{\# I^c}$. For each
$r\in P_J(F)\backslash G(F)$ evaluate the kernel at $(rx,rx)$ and
multiply it by `TwistedParabolic.tauHat` at $H(rx)-p$. This gives the
orbit version of the signed sum in `Basic`. `quotientDiagonal` evaluates
it on a chosen representative of `RestrictionSplitCentre.CanonicalQuotient`.
These are formulas for arbitrary input functions and masks. Independence
of representatives, unfolding and convergence require separate results.

## Source

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See lines 4578–4587, 4688–4697 and 4726–4732 for the twisted cones,
9217–9220 and 9443–9456 for the average and kernel, 9513–9519 for the
signed sum, 9567–9586 for the class restriction, and 10265–10272 for
the two expressions of the full kernel.
