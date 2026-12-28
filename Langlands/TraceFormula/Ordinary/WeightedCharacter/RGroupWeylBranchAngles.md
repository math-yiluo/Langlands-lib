# Strict maxima for angular frequencies of Weyl branches

`RGroup.WeylBranchAnglesStatement` concerns a semistandard spectral index
$p$ over a nonarchimedean local field, with a model $m$ of its Levi $M$
and compact data $d$. Suppose the given torus $S$ is a closed split
subtorus of $G$, its centralizer lies in $M$, and $M$ is exactly the
centralizer of a cocharacter $c$ of $S$. Take $z=c(t)$ with $t\ne0$ and
$t^k\to0$. For each class $w$ in the finite left Levi quotient of the
relative Weyl transporter from $M$ to itself, take a compact lift $n_w$.

Write $J$ for the indices of the integral basis of the rational valuation
image of $m$. The unitary unramified character $\chi_x$ has coordinates
$(e^{ix_j})_{j\in J}$ in `m.unitaryCoordinates`. There are continuous real
linear forms $b_w$ on $\mathbb R^J$ with

$$
\chi_x(n_w^{-1} z n_w)=\exp(i b_w(x)).
$$

For each $w$ there exists a direction $x$ such that $b_w(x)>b_v(x)$
for every $v\ne w$.

This internal result gives the exposed linear forms in the Weyl dimension
criterion. Their coefficients come from the valuation lattice. Distinct
classes have distinct valuations by compactness of the intersection of
the center with the common norm kernel and escape of ratios of conjugates.
Monomial changes of torus coordinates transport a strict maximum to every
branch.
