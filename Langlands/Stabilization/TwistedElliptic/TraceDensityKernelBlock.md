# Trace ratios in coordinates adapted to a common kernel

The change of tangent coordinates between two central extensions has
block form when the kernel coordinates agree. With the kernel listed
first and quotient lifts listed second, the matrix is

$$
  \begin{pmatrix} 1&A\\0&Q\end{pmatrix}.
$$

`kernelBlock` reindexes this matrix by a single finite ordinal, as in
`TraceDensity.Chart`. Its determinant is $\det Q$. This calculation allows
the lifts to differ by kernel directions. For tangent matrices pulled back
from the quotient, the first vectors contribute zero. `RelatedBy.quotient`
uses the sum over the disjoint union to remove those terms in each of the
remaining columns and gives a change of coordinates by $Q$.

`RelatedBy.cross_kernelBlock` applies the Gram determinant formula of
`TraceDensityGram` twice. The two coordinate matrices have the same
determinant and hence contribute the same square. Injectivity of the
coefficient map recovers an equality of cross products in the original
field. This works for representations of different sizes and parameter
spaces of different dimensions.

Taking norms, powers and nonnegative square roots gives
`Chart.density_mul_of_kernelBlock`. For a nonzero denominator on both
sides, `Chart.factor_of_kernelBlock` inserts any positive intermediate
density $z$ into the quotient ratio. In the comparison of projections the
intermediate chart can come from the target rational stabilizer. These are
conditional linear algebra identities. They do not supply the charts or
the changes of coordinates.
