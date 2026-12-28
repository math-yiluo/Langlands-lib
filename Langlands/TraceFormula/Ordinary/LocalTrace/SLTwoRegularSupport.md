# Compact support of regular split orbital integrands

For a locally compact, nontrivially normed ultrametric field $F$, write
$G=\mathrm{SL}_2(F)$, $M$ for its diagonal subgroup and $Q=G/M$.
`integrable_regular_split` proves the three fixed regular split integrals
in [SLTwoConvergenceStatement](SLTwoConvergenceStatement.md) for continuous
compactly supported tests. The measures are Haar on $G$ and on $M$ with
norm-one units of $M$ of mass one, and any measure on $Q$ satisfying the
Weil identity. The height lattice has positive generator $\ell$. The result
is pointwise for every diagonal element with nonzero discriminant. It
does not estimate the outer integral in the diagonal variable.

## The projector bound

For $\gamma=\operatorname{diag}(a,b)$ set `eigenGap` equal to $a-b$.
The discriminant is $-(a-b)^2$ by
[SLTwoDiagonalRegular](SLTwoDiagonalRegular.md). Put $y=x\gamma x^{-1}$.
Subtracting $bI$ leaves the first column of $x$ times $a-b$ times the
first row of $x^{-1}$. The maximum norm in this column is the second row
norm of $x^{-1}$ by the determinant-one inverse formula. The product of
the two row norms of $x^{-1}$ is $\exp(w(xM))$, where $w$ is
`quotientWidth` from [SLTwoQuotientMeasure](SLTwoQuotientMeasure.md).
Thus the ultrametric inequality on entries gives

$$
 \|a-b\|\exp(w(xM))\le \max(\operatorname{cartanRadius}(y),\|b\|).
$$

Width sublevels are compact. Every coset has a representative in the
zero-height slice, obtained by a diagonal translation using the height
lattice. On the slice the exponential of width equals the Cartan radius.
Thus a width sublevel is a closed subset of the projection of a compact
Cartan cutoff. For $a\ne b$ the bound above confines the inverse image
of a compact set under $xM\mapsto y$ to a width sublevel, using
$w\le\exp(w)$. Continuity makes the inverse image closed. Applying this
to the two compact test supports gives compact support of the orbital
product on $Q\times Q$.

## The two weights

`continuous_orbitalConstant` uses the exact lattice formula
`truncatedWeight_eq`. Left diagonal translation of either inverse
representative preserves the volume weight, hence the entire function of
the lattice parameter whose constant term defines `constantWeight`.
Right translation by integral matrices preserves both heights. Applying
`continuous_orbitalWeight` separately to the real and imaginary parts
therefore gives continuity without assuming uniqueness of constant terms.
The volume weight is continuous by `continuous_orbitalVolume`.

Every compact subset of $Q$ has bounded width and hence finite measure
by `eq_sliceMeasure` and `sliceMeasure_quotientWidth`. The product measure
is finite on compact sets as well. Multiplying the orbital product by
either continuous weight preserves compact support, proving all three
integrability claims.
