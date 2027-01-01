# Adapted bases and normalized parameter volumes

For a closed kernel inclusion $i$ and an fppf quotient $π$ with smooth kernel,
`adapted` extends any rational Lie basis of the kernel by lifts of a rational
Lie basis of the quotient. Smoothness of the projection follows from
`IsFppfQuotient.smooth_of_smooth_kernel`. Hence its differential is surjective
by `Lie.targetMapLinear_surjective_of_smooth`. The identification of the kernel
on all scheme tests also applies to dual numbers, so
`lie_range_kernelι_eq_ker_targetMapLinear` and `SubgroupFunctor.lie_eq_range`
identify the kernel of the differential with the range of the injective
kernel differential. Choose a linear right inverse to the quotient differential.
Adding its values to the image of the first differential identifies the direct
sum with the middle tangent space, giving the asserted basis.

The first and last coordinates of `split` use the same ordering as this basis.
For $r>0$, `split_ball` identifies the sup norm ball of radius $r$ with the
product of the two balls of that radius, including when a dimension is zero.
Under the resulting homeomorphism the additive Haar measure is a constant
multiple of product Haar measure. Evaluating at $r$ and at $1$ and dividing
eliminates the constant. This gives `ball_mul` for the additive measures of
[RationalGaugeLevels](RationalGaugeLevels.md).
