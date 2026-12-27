# The Picard group of the geometric adeles

`GeomAdeles.pic` adapts the idempotent patching argument of
`Elliptic.GeometricAdeles.pic` in `Langlands.Stabilization.Elliptic.LocallyFromAdelicLocusProof`
to arbitrary universes and to the convention
\(B=\overline F\otimes_F\mathbb A_F\).

A finite family in \(B\) comes from a single finite extension \(E/F\), by adjoining
the finitely many algebraic coefficients in tensor expressions for the family.
The inclusion of \(E\otimes_F\mathbb A_F\) into \(B\) is injective by flatness,
so any relation saying that the family sums to one already holds there.
Under `numberFieldAdeleTensorEquiv` this gives a family generating the unit ideal
of \(\mathbb A_E\). The lemma `exists_adele_idempotent_patch` supplies pairwise
orthogonal idempotents whose weighted sum of the family is a unit. Mapping back
to \(B\) preserves these properties.

For an invertible module, write \(1=\sum_i f_i(x_i)\) using the evaluation
isomorphism with its dual. The patched functional \(\sum_i e_i f_i\) sends
\(\sum_i e_i x_i\) to a unit by orthogonality and idempotence. Thus it is
surjective, and hence an isomorphism between invertible modules. This gives
triviality of the Picard group used to descend the factorization.
