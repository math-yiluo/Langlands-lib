# Realizing a prescribed representative of the marked class

Consider matrix pairings $P,Q$ with data $U,V$ over one central parameter,
ambient markings, agreement at the target full torus and the same projection
of the Weil group. Fix a transport of the marked spaces along $e$ and a
[full lift](FullLift.md) $M=(d_M,u_M)$ of a total cocycle $z$ on the target.
Write $j$ for the full torus embedding there.

`LiftRealization` records an alignment $x$ in the ambient dual group for
which $x s_U x^{-1}$ differs from $j(d_M)s_V$ by a central factor, and
$u_M(w)$ is a [Weil difference](MarkedWeil.md) at $x$ for every $w$.
For a Baire topological Weil group `markedClass_eq_iff_realization` proves
that such an alignment exists exactly when $[z]$ equals the
[canonical marked class](MarkedClass.md) of the transport.

## From the class to the matrices

Start with any alignment and difference representatives $(d,u)$.
Equality of classes makes the quotient of the total cocycles a boundary.
By surjectivity of restriction to the image torus, its defining point is
$(\operatorname{pull}_{\rm image}t)^{-1}$ for a full torus point $t$.
`change_of_class_eq` applies `relativePair_change` to obtain new coordinates
$$
 d'=td\,\hat\theta(t)^{-1},\qquad u'_w=tu_w({}^wt)^{-1}
$$
at the alignment $j(t)x$. The resulting total cycle equals $z$.
The equality of the vertex coordinates says $d'd_M^{-1}$ restricts
trivially on the simply connected side, so its matrix is central.
For each $w$, equality on the image torus means $j(u_M(w)(u'_w)^{-1})$
lies in the marked torus by [exactness for the dual norm](MarkedComplex.md).
Left multiplying the target Weil lift by the inverse of this matrix gives
exactly the requested difference, preserving its action on the full torus.

## From the matrices to the class

For a realizing alignment, take an actual twist difference $d$ and use
$u_M$ itself for the Weil differences. Centrality of the discrepancy in
the twist gives equality of the vertex coordinates. The pair is thus
exactly the cycle $z$, whose class equals the canonical class by
`markedClass_eq`. This argument does not presume a splitting of any new
extension.
