# Uniform split orbit bounds for constant terms

`IsSmoothRationalEigenfunction` combines `IsAdelicSmoothFunction`, left
invariance under the rational points and `IsCenterEigenfunction`. This
class has no prescribed growth exponent or compact types.

`IsCenterEigenfunction.constantTerm` proves that a smooth adelic function
invariant under rational points retains the center eigenfunction condition
when averaged along the radical of any standard parabolic. For a central
operator $z$ acting by $c$ on all the original slices, apply
`IsUnipotentAverageRegular.centerAction_subgroupConstantTerm_eq_zero`
to $z-c\,1$. Rational invariance supplies invariance under the rational
radical, and adelic smoothness supplies a common open level. The vanishing
on the new slices gives the same scalar $c$.

`exists_constantTermDimensionBound_of_center` gives a single dimension
bound for the positive split translates of each proper standard constant
term, uniform over these functions and their eigenvalues. The slices of
the average are smooth by `subgroupConstantTerm_slice_mem`, and
`inducingConstantTermCovariance` gives left invariance by the adelic
radical. This allows `exists_splitOrbitBound_of_center` to be used for
each parabolic. Take the finite supremum of its bounds over the standard
indices, including the full index. The estimate concerns each orbit span
separately.
