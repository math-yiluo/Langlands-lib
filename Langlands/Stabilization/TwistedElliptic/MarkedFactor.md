# The ambient restriction of the marked obstruction

Let $U,V$ be matrix data for the same twisted matrix group and the same
central parameter $b$. Use the target marking $j$ for the full dual torus.
For an alignment by $x$ and differences $d,u$ the defining identities read
$$
 j(d)=x s_U x^{-1}s_V^{-1},\qquad
 j(u_w)=x g_w x^{-1} k_w^{-1}.
$$
Here $g_w,k_w$ are first coordinates of lifts in the two data and $k_w$
implements the required Galois action on the marked target torus.
[`differenceLift`](MarkedFactor.lean) uses these representatives as a
[full lift](FullLift.md) of the continuous [relative cycle](MarkedContinuity.md).
Its second coordinate is the inverse of the restriction of $d$ to the
simply connected side. Continuity of the relative cycle uses that the
Weil group is a Baire topological group.

## The factor and its sign

`matrixFactor_mul` applies $j$ to the commutator identity of the full lift.
Conjugation by $s_V$ implements the twist. Substituting both differences
and using the defining conjugation relations in $U$ and $V$ gives
$$
 j(\operatorname{factor}(w))\,a_V(w)=a_U(w).
$$
The source cocycle commutes with $x$ and the target cocycle commutes with
the remaining torus elements. These are precisely the two commutations
used when cancelling the matrix products.

Write the two cohomologies to $b$ in torus coordinates. The centre criterion
and [conjugation on the centre](MatrixFactor.md) express the cocycles as
$b(w)j(t/{}^wt)$ and $b(w)j(v/{}^wv)$, respectively, with $t,v$ trivial
on the simply connected side. Injectivity of $j$ now gives
$\operatorname{factor}(w)=(v/t)^{-1}{}^w(v/t)$ in `factor_is_boundary`.

## Consequence for the canonical class

`ambientClass_markedClass` assumes both ambient markings, agreement of
the embeddings at the target torus, a common projection, and a transport
of the marked spaces. Choose an alignment and representatives as in
[the construction of the marked class](MarkedClass.md). By
[`FullLift.ambientClass_eq`](AmbientClass.md) the inverse ambient restriction
is represented by the factor paired with the identity. The preceding
central element $v/t$ exhibits this pair as a boundary. Thus the restriction
is trivial. The marked class itself may still carry information in the
kernel of restriction. No passage from local to global cohomology is used.
