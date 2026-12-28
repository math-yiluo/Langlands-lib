# Weyl weights of finite central quotients

`WeylQuotient.comparison` proves equality of the Weyl averages used
in Arthur, *Unipotent Automorphic Representations: Global Motivation*,
§8, Lemma 8.2, pp. 56–57. The hypotheses include torus conjugacy and
`TorusImage`, existence of a pair of full Weyl systems for which the
torus upstairs maps onto the one downstairs.

For such a pair, `QuotientRoots.orient` chooses compatible chambers.
An element upstairs normalizes the first torus exactly when its image
normalizes the second. For the reverse implication take a $k$th root
of each torus point with $k$ the kernel order. After conjugation, the
root has the same image as some point of the first torus. Their $k$th
powers agree since the kernel is central of order $k$.

Let $i,j$ index representatives $u_i,v_j$ upstairs and downstairs.
Choose a lift $x_j$ of $v_j$. Left translation by $x_j$ permutes the
upstairs classes, while right translation by $q(u_i)$ permutes the
downstairs classes. The classes of
$$x_j u_i,\qquad v_j q(u_i)$$
correspond under the quotient. `intertwined` uses evaluation of
characters to show that the two induced actions commute with pullback.
`TorusIsogeny.det_equal` and `QuotientRoots.signs` give equal summands,
including the zero contributions at singular actions. Summing over
both indices and using the two permutations gives equality of averages.
This argument needs no injectivity on normalizer classes. Independence
of Weyl choices gives the result for any pair of systems.

`reduce` combines this comparison with `EllipticLift.geometry` and
the centralizer induction. In addition to the earlier enumeration,
conjugacy, torus comparison, quotient realization and disconnected
comparison hypotheses, it requires `TorusImage` and reductivity of
proper elliptic connected centralizers.
