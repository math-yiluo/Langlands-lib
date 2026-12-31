# Linear polynomial bound for the spherical function of SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field with
uniformizer $\pi$. For $g\in\mathrm{SL}_2(F)$ of Cartan level $n$,
`spherical_le_cartanWeight` proves

$$\Xi(g)\leq(2n+1)|\pi^n|_F.$$

Here $|\cdot|_F$ is the absolute value normalized by Haar scaling and
$\|\cdot\|$ is the field norm. Together with `cartanWeight_le_spherical`
this compares the weight in `SLTwoCartanSchwartz` with the spherical
function of `SLTwoSphericalMeasure` up to a polynomial of degree one.

The argument derives the estimate from the small-entry probability bound
and `upperWeight_eq`. By bi-invariance under the integral subgroup $K$
and `cartan_dominant` it suffices to treat a diagonal matrix
$m=\operatorname{diag}(a,d)$ with $\|d\|\leq 1$. The order from
`SLTwoDiagonalLattice` gives $\|d\|=\|\pi^n\|$ since the Cartan
radius is $\|d\|^{-1}$ and $n$ is the smallest admissible index.

For $k\in K$, the bottom row of $km$ has norm
$\max(\|k_{10}a\|,\|k_{11}d\|)$. When $\|k_{10}\|\geq\|\pi^{2n}\|$,
choose $j\leq 2n$ with $\|k_{10}\|=\|\pi^j\|$. Otherwise choose $j=2n$.
In the latter case the determinant gives $\|k_{11}\|=1$, so the second
entry has norm $\|\pi^{2n}a\|$. In both cases $\|k_{10}\|\leq\|\pi^j\|$
and the row norm is at least $\|\pi^ja\|$. Thus the spherical integrand
is bounded by the sum over $0\leq j\leq 2n$ of `sphericalSummand`,

$$\mathbf 1_{\|k_{10}\|\leq\|\pi^j\|}\, |\pi^n|_F/|\pi^j|_F.$$

Each summand has integral at most $|\pi^n|_F$ by `smallEntry_le`.
