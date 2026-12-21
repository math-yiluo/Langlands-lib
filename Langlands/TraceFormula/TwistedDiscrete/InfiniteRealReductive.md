# A real reductive structure on the infinite adelic group

`MatrixRealization.infinite_realReductiveGroup` constructs a real reductive
structure on `InfiniteAdelicGroupPoints F G` for a connected reductive group
over a number field. It keeps the given topology and group law.

The proof passes to the Weil restriction from the number field to the rationals
and then extends scalars to the reals. Both steps preserve connected reductivity.
To compare the groups of points, transport the infinite adele topology to
\(F\otimes_{\mathbb Q}\mathbb R\) by `realTensorEquiv`. With the first tensor
factor fixed, a pure tensor depends continuously on the real variable at every
place. Thus the tensor point homeomorphism for Weil restriction applies.
Following its inverse and the coefficient identification in the appropriate
order gives a homeomorphism from the infinite adelic group to the real points
of the restriction. Compose with the homeomorphism for base change.

The self-adjoint realization theorem on the resulting real group supplies a
closed matrix embedding with transpose-stable image. Its equations are given
by `affineMatrix_range_isPolynomiallyDefined`. Precomposition by the point
homeomorphism preserves the range, so `nonempty_realReductiveGroup` applies.
