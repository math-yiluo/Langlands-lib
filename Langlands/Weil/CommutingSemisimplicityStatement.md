# Pointwise semisimplicity and complete reducibility

`Langlands.CommutingSemisimplicityStatement` concerns an arbitrary group
acting on a finite-dimensional vector space over an algebraically closed
field. Suppose that all the operators in the image commute. Then the
representation is completely reducible if and only if each of its operators
is semisimple. Complete reducibility means that each subrepresentation has
an invariant complement. No continuity or finiteness of the group is assumed.

This is a linear algebra comparison for the Weil test in §1.5 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3). For the real
orthogonal centralizer calculation in Appendix E.1 one needs a decomposition
of the standard representation, whereas the local parameter test imposes
semisimplicity element by element. The comparison itself is stated here.
In one direction an irreducible constituent of a commuting family is a
common eigenline. In the other, such lines span and hence give a decomposition.

The lemma `Langlands.joint_eigenspaces_span` proves the spanning assertion
for any commuting family of semisimple operators. It uses the simultaneous
generalized eigenspace theorem of `Mathlib.LinearAlgebra.Eigenspace.Pi` and
replaces each maximal generalized eigenspace by the corresponding eigenspace.

The theorem `Langlands.CommutingSemisimplicityStatement.realWeil` proves a
reduction to the comparison for commuting images. In characteristic zero,
over an algebraically closed coefficient field and in finite dimension, it
suffices to test the operators at $z\in\mathbf C^\times\subset W_{\mathbf R}$.
The kernel of the Galois projection is exactly the image of this subgroup,
so its operators commute. The projection takes only the identity and complex
conjugation as values. The proof restricts using
`Langlands.finiteDimensionalNormalRestrictionSemisimplicity` and ascends
using `Langlands.finiteIndexSemisimplicityAscent`. The operator attached to
$j$ need not commute with those of $\mathbf C^\times$.
