# Satake parameters selected by discrete tests

The outside factors in Arthur, *A stable trace formula I*, §3,
(3.7)–(3.10) and Lemma 3.2, use a family of unramified conjugacy classes.
`Satake.Selected D L π p` expresses how to attach such a family to an
irreducible class for a discrete component. There must be an infinitesimal
character and an away Hecke character giving a label on π, and p must
realize that character on the full away group. The smooth structure and the
inflation to the adelic group come from D.

`existsUnique_of_test` starts with a class on the support at radius t and a
nonzero value of its character on a lifted test. It assumes matching levels,
commutativity of the spherical algebras outside V, a surjective Satake
transform with the given levels and inclusion of its bad places in V.
`DiscreteComponent.label_of_nonzero` gives a label. Applying
`existsUnique_realizes` to that label gives the required family.

Uniqueness across labels follows from `localValue_of_labels`. When V is
contained in T, a vector fixed by the outside level for V is also fixed by
the one for T. At a place outside T take a local double coset transversal
from the spherical character of the first family. Its single-place image
works for **both** outside levels. On a common nonzero fixed vector the
two sums therefore coincide. Cancelling the vector gives equality of the
eigenvalues. Separation by the Satake transform proves `Selected.restrict_eq`
and, for equal sets, `Selected.unique`.

If the spherical algebras commute outside T, the same fixed vector and the
original infinitesimal character give a new label by `exists_heckeLabel`.
The comparison of local eigenvalues and `realizes_of_single` prove
`Selected.restrict` without a further surjectivity hypothesis. Restricting
two families to the complement of the union and using uniqueness proves
`Selected.toClass_eq` for incomparable sets under commutativity there.

`Selected.spherical` supplies the degree and involution bounds from the
unitary representation. `Selected.unitary` uses `HermitianTransform` to
identify the dual involution on parameters. `Selected.finiteOrder` uses
`Spherical.finiteOrder` with uniform Hecke coefficient growth for each
weight and the analytic continuation hypothesis `HasContinuation` for
its product. These transform, growth and continuation hypotheses remain
explicit inputs.
