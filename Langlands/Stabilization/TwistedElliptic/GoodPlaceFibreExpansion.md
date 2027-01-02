# Rational fibres of the nonidentity diagonal

This is an internal decomposition for the scalar part of
`GoodPlaceKernelMatchingStatement`. A comparison of nonidentity terms can
be made separately for each value of a common local invariant. The
claim here concerns the decomposition on one group.

Fix a semisimple group with gauge level $a$ and a rational fundamental
domain $D$ for the pushforward $m$ of the level measure. Take a locally
compact Hausdorff totally disconnected topological group $L$, a continuous
projection $p$ to $L$ and a continuous homomorphic section $j$. Assume
`GaugeLevel.IsAwayFactor` for $w$ with these maps and this domain.

A continuous label $c:L\to Z$ takes values in a totally separated space.
`HasRationalLabels` requires a finite tuple $J$ of continuous adelic
coordinates and a function $r:F^n\to Z$. For every conjugate $g=x^{-1}qx$
of a principal point the value $J(g)$ must be the principal vector of
some $t\in F^n$ with $c(p(g))=r(t)$. There is no continuity condition on
$r$. The model is given by conjugation-invariant rational polynomial
coordinates and their values at a single finite place. The condition
itself does not demand invariance on every conjugacy class.

For a locally constant compactly supported complex function $b$ on $L$,
write $h(g)=\Re(w(g)b(p(g)))$. The function `fibreDiagonal` at $z$ is

$$D_z(x)=\sum_{q\in A(F)}1_{\{z\}}(c(p(x^{-1}qx)))h(x^{-1}qx)
         -1_{\{z\}}(c(p(1)))h(1),$$

where the sum uses the rational image subgroup. In particular the
subtraction takes place only in the fibre containing the identity.
`GoodPlaceFibreExpansionStatement` asserts that just finitely many of the
functions $D_z$ are nonzero, that every $D_z$ is integrable on $D$, and that

$$\sum_{z\in Z}\int_D D_z(x)\,dm(x)=a.\mathrm{awayRemainder}(D,p,w,b).$$

The reason to expect finiteness is the discreteness of principal vectors
in the adeles together with the compact support of the inserted test.
A clopen local cutoff can therefore isolate a contributing value among
all the others. This permits use of trace class for local test functions
without an assumption of absolute convergence after integrating individual
rational terms. Neither a matching identity between different groups nor
a description of a fibre as a single orbit is asserted.
