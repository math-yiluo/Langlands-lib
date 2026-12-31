# From a local stabilizer model to common charts

For an inner form \(B\) of the enlargement \(H\), suppose \(J\to B_K\)
is a homomorphism over a coefficient ring \(K\). `CompatibleDifferentials`
asks for a field \(E\) over \(K\) and one \(E\)-linear equivalence of
the Lie kernels of \(J\) and \(I\). For every matched pair of representations
of \(B,H\), the differential on \(J\) and the differential on \(I\)
must correspond by matrix conjugation under this equivalence. The
conjugating matrix may depend on the representations.

`common_of_compatible` takes \(K\) to be a complete nontrivially normed
field and \(J\) smooth affine. It assumes topological group identifications
of the two subgroups with \(J(K)\) and \(I_K(K)\), with projections to
the ambient local points agreeing with the respective homomorphisms.
The Lie equivalence is composed with the inverse base change comparison
for \(I\). The embedding \(I\to H\) followed by the second representation
is closed, so `tangentTrace_pullAlong_nondegenerate` gives nondegeneracy
on \(I_K\). The matrix formulas for the point projections verify the
realization conditions. `exists_common_regular` now supplies parameters
and a comparison matrix simultaneously for all matched pairs.

`localChartsAt_of_model` applies this argument at a place \(p\), assuming
a smooth affine closed model whose point image is the local stabilizer
and whose differentials satisfy the compatibility above. The two
identifications are `IsPlacewise.atOnly_of_model` for the stabilizer and
`atOnly_image` for the image of \(I\). Properness in `chartField_at`
gives completeness of the norm used for the chart test.
