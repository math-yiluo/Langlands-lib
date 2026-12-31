# Compatible product charts give the local slices of a special projection

`Enlargement.InnerProjection.Comparison.ProjectionCharts` records local
coordinates sufficient for `LocalSlices`. It packages the product
coordinates of `ProjectionChartSlice` and the changes of basis of
`TraceDensityKernelBlock`. It is an internal criterion for the local
measure comparison.

At a place, the kernel chart is centered at the identity and is an open
embedding on a ball about zero (`OpenOnBall`). The source and rational
source are parametrized by multiplying the respective images of a kernel
parameter by lifts of quotient parameters. Projecting the lifts gives the
parameters in the two quotient charts. These conditions are imposed upon
evaluation, with the rational charts taking values in the indicated
subgroup images. There is a fifth, reference chart on the image of the
target stable subgroup. The rational source, reference and rational image
charts have nonzero Gram determinants (`Chart.RegularGram`). Over one
nontrivial scalar extension the two changes of tangent matrices are
`RelatedBy` the block matrix with diagonal blocks \(1,T\) and the matrix
\(T\), respectively, with \(\det T\) a unit.

## From charts to slices

`ProjectionCharts.slices` uses the Gram determinant transformation of
`RelatedBy` to deduce the two remaining nonvanishing assertions. Write
\(C,E,A,B,J\) for the positive densities in the total, stable, quotient,
reference and image charts. `Chart.factor_of_kernelBlock` gives
\(C/E=(A/B)(B/J)\). Thus the same reference tube works for both
comparisons involving it, and the image ratio is exactly
\((C/E)/(A/B)\). The equivalence `ratioAt_iff` interprets these three
ratios at the place using its prescribed modulus power.

Evaluation is injective on each one-place subgroup of an affine group by
`ext_atPlace`. A closed immersion is injective on coefficient points by
monomorphism. `CentralSequence.points_exact` identifies the pointwise
kernel by the defining subgroup functor equality, in particular giving
triviality on the included torus. Applying `hasSlice_tubes` twice, once
with identity inclusions and once with the two rational subgroup
inclusions, gives both slice conditions for all sufficiently small radii.
`kernel_ball_eventually` supplies compact closure and the neighborhood
condition for their common kernel set. This implication assumes the
coordinates and does not assert their existence.
