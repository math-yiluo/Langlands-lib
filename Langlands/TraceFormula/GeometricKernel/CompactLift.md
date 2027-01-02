# Compact smooth tests in the norm-one chart

Write $A=G(\mathbb A)$, $H=G(\mathbb A)^1$, $Z$ for the canonical positive
centre, and $\pi$ for `canonicalNormOneProjection`. The linear lift is

$$
  (\operatorname{compactLift} f)(zx)=w(z)f(x),\qquad z\in Z,\quad x\in H,
$$

where $w$ is `smoothWeight` from `SmoothLift`. This is an internal
construction for passing between the ordinary norm-one chart and the
full adelic geometric kernel. Its support lies in the image of the product
of the compact support of $w$ with any compact set containing the support
of $f$.

`average_eq_canonicalNormOneAverage` compares the two central integrals on
$H$ by the measure-preserving equivalence `positiveCentreEquiv`. Constancy
on central fibres identifies `average` on $A$ with the pullback by $\pi$
of `canonicalNormOneAverage`. Since the integral of $w$ is one, the latter
average of `compactLift` is precisely $f$.

Suppose $f$ is continuous with compact support, the infinite slices of
$f\circ\pi$ are plot smooth, and $f$ is invariant under left multiplication
by the image under $\pi$ of an open subgroup of the finite adeles of $G$.
`exists_restrict_test` constructs an adelic test restricting to $f$. Multiply
$f\circ\pi$ by a smooth cutoff of the infinite coordinate equal to one on
the infinite projection of the support of $f$. The finite coordinate is
unchanged by $\pi$, so the support lies in a product of compact sets.
The cutoff preserves the left level. Applying `exists_common_left_level`
to the function composed with inversion supplies an open right level.
The infinite slices are smooth by multiplication.

`compactLift_isTest` applies `fibreLift_isTest` to this extension, since
only its restriction to $H$ enters the lift. The proof uses no compact-type
finiteness or bounds on integrals of derivatives.
