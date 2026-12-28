# Exact stabilization of the SL₂ kernel on elliptic support

Let $F$ be a locally compact, nontrivially normed ultrametric field,
$G=\mathrm{SL}_2(F)$ with its Borel structure and $dg$ a Haar measure.
Take continuous compactly supported tests $f_1,f_2$ transforming by the
inverse of the same circle character of the centre. Suppose the topological
support of $f_1$ is contained in the elliptic set. Both central quotient
integrals use the pushforward of $dg$.

## Removing truncation

`conjugatingSupport` projects the topological support of

$$
 (x,y)\longmapsto f_1(x)\overline{f_2(y^{-1}xy)}
$$

to the second coordinate. It is compact by the uniform Cartan bound in
[SLTwoEllipticSupport](SLTwoEllipticSupport.md). For any cutoff containing
this projection, `truncatedKernel_eq_ellipticTerm` gives the exact equality

$$
 K^T(f_1, f_2)=\int_{G_{\mathrm{ell}}}f_1(x)
    \int_G\overline{f_2(y^{-1}xy)}\,dy\,dx.
$$

Indeed [SLTwoGroupKernel](SLTwoGroupKernel.md) pulls the kernel back to
the group. On points where the product is nonzero the cutoff is one.
The first test vanishes outside the elliptic set, giving the indicated
restriction. This finite-cutoff identity only needs the covering property
and compact support of the first test in addition to continuity,
equivariance and elliptic support.

As the norm of the parameter tends to infinity the cutoff eventually
covers any given compact set. `eventually_truncatedKernel_eq_ellipticTerm`
therefore holds along every `regionFilter` and
`hasConstantTerm_of_elliptic_support` takes the constant polynomial with
this value. Neither step uses Weyl integration or uniqueness.

## Geometric formulas

A diagonal element has a characteristic root in $F$ and the elliptic set
is invariant under conjugation. Hence the first test vanishes at every
conjugate of every diagonal element. `split_terms_eq_zero` proves pointwise
vanishing for the unweighted orbital product, the lattice weight and the
volume weight. No normalization of the auxiliary measures enters this
vanishing.

`geometric_of_elliptic_support` assumes `UniqueConstantTerm` on the chosen
region to evaluate the selected `localDistribution`. The preliminary
geometric formula and the volume formula of
[SLTwoVolumeWeight](SLTwoVolumeWeight.md) then both hold, since the
correction term and both split contributions vanish. In particular
`volumeDistribution` equals the elliptic integral above. These conclusions
concern the stated elliptic support class.
