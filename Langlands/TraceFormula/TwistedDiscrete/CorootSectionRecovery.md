# Recovering face terms from coroot sections

`HasPolynomialCorootModes` asks for one finite-dimensional space of scalar
profiles for each spectral window at a fixed face and finite level. Its
dimension must be bounded by a polynomial in the cutoff. The space contains
`relativeHeightModes` for every `IsCuspidalFaceTerm` in that window, so all
base points and all eligible eigenvalues use the same space.

## Evaluation and rank

Let $V$ be a finite-dimensional space of functions of the group argument
and $W$ a finite-dimensional space of scalar functions of the height.
`exists_reconstruction_space` treats any family $f(t,x)$ with sections in
$V$ and scalar profiles in $W$. Given two fixed maps $p$ and $b$, all
functions $x\mapsto f(b(x),p(x))$ belong to a space of dimension at most
$\dim W\cdot\dim V$. In fact `EisensteinJet.exists_evaluationEquiv` selects
$\dim W$ heights. The linear map on that many copies of $V$ evaluates each
copy at $p(x)$, inverts the evaluation isomorphism, then evaluates at
$b(x)$. Its range gives the required space, including when $W$ is zero.

For a represented face term $\psi$, take $p$ to be the norm-one projection.
The minimal height of $p(g)$ lies in the real coroot span.
`corootHeight_normOne` applies `splitDual_eq_sum_relativeCoroot` and
`splitDual_minimalHeight` to identify the parabolic height with the coroot
height of the relative weight coordinates $b(g)$ of this minimal height.
By `heightSection_height` the section there takes the value $\psi(p(g))$.
The omitted central factor can be moved to the right. The constant term
commutes with right translations, and the original representative is
invariant under this factor. Thus `IsCuspidalFaceTerm.recover` gives
$\psi(p(g))=\psi(g)$ and recovers the whole function.

`HasPolynomialCorootModes.rowSpan` applies the reconstruction bound to
`corootSection_profile` and `polynomial_coroot_sections`, then bounds the
span of any finite family by this range. The polynomial exponents add.
This is a derived reduction of the row count. It assumes the joint scalar
bound, the inducing radial statement, the coroot height equation, the
compact and frame hypotheses, and discrete trace class for the inducing
Levi.
