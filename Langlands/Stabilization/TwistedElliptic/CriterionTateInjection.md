# Degree-two injectivity from a subgroup

Let \(G\) be finite, \(D\le G\), and \(X\) a \(G\)-module free over the
integral scalar ring, with \(X^D=0\). Consider an exact sequence
\[
  0\longrightarrow A\longrightarrow I\xrightarrow{p} C\longrightarrow 0
\]
of \(G\)-modules. Suppose that a Tate class \(c\in H^2(G,C)\) restricts
to the image of \(H^2(D,I)\). Then `tensor_injective_two_of_tate_lift`
gives injectivity of
\[
 H^2(G,A\otimes X)\longrightarrow H^2(G,I\otimes X).
\]
This is the cohomological part of the principal idèle argument in
`CriterionIdeleInjection`.

First, `corestriction_surjective_of_no_fixed` proves that corestriction
from \(D\) to \(G\) is onto in Tate degree \(-1\) for \(X\). Indeed, a
representative \(a\) of a global class is killed by the \(D\)-norm since
the norm lands in \(X^D\). It thus defines a class for \(D\), and
`corestriction_minusOneClass` sends this class to the one represented
by \(a\) for \(G\).

Next, `tensor_surjective_of_tate_lift` writes every Tate class in degree
one for \(C\otimes X\) as a cup product of \(c\) with a class in degree
\(-1\), using `freeTensorCup`. Write the second factor as a corestriction.
The projection formula with the given lift of the restriction of \(c\),
in `tensorH2Cup_corestriction_mem_range`, puts the product in the image
of the degree-one map induced by \(p\otimes 1_X\).

Tensoring the sequence on the right by the free module \(X\) preserves
short exactness. Surjectivity just proved makes the connecting map from
degree one zero. Exactness now gives a monomorphism in Tate degree two,
which `injective_two` transports to ordinary group cohomology by the
natural comparison isomorphism.
