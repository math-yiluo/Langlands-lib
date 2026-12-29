# A closed local model and its one-place subgroup

Let \(H\) be a group scheme over \(F\). For an \(F\)-algebra \(K\) and
a homomorphism \(i:J\to H_K\), `modelMap` takes \(J(K)\) into \(H(K)\).
It first applies \(i\) and then forgets the change of base.
`modelMap_matrix` says that evaluating a representation of \(H\) on the
result amounts to evaluating its pullback restricted along \(i\).
This follows from the affine matrix formulas for restriction and pullback.

Assume the groups are affine and \(K\) is a topological ring. The point
map of a closed immersion is a topological embedding. The comparison
`Lie.affineBaseChangeEquiv` is the inverse of the continuous multiplicative
base change equivalence, hence also a topological embedding. Their composite
gives `isEmbedding_modelMap`.

For a number field and \(K=F_p\), let membership in an adelic subgroup
\(S\) be determined by subgroups \(T_v\) at the places \(v\). If \(T_p\)
is the range of `modelMap` for a closed immersion, `IsPlacewise.atOnly_of_model`
identifies \(J(K)\) with the subgroup of \(S\) supported at \(p\), as
topological groups. The proof first restricts the embedding to its range
and then uses `IsPlacewise.atOnlyEquiv`. Projection to \(p\) recovers
`modelMap` by the insertion identity.

For a closed immersion \(I\to H\) defined over \(F\), `atOnly_image`
gives this identification for \(I_K(K)\) and the adelic image. Here one
can first forget base change on \(I_K(K)\) and then apply the immersion.
The local range is unchanged by surjectivity of the base change equivalence,
and `adelicImage_isPlacewise` supplies the membership test.
