# A regular conjugacy class for a prescribed Weyl action

The internal statement `RegularWeylTwistStatement` takes the same data as
`AdmissibleWeylTwistStatement`. In particular the geometric isomorphism
$w$ from the torus $U$ to the coinvariant torus of $S$ satisfies
$r_\sigma(\sigma w(a))=w(\sigma a)$ for suitable ambient Weyl elements.

It asks for a simply connected quasi-split group $D$ over the number field,
a Galois-equivariant homomorphism $p$ on geometric points into the ambient
group with twist-fixed image, and a point $z$ of $D$ over the algebraic closure.
There must be a closed torus $C$ through which every generalized point
centralizing $z$ factors. Also, $p$ must send geometric points centralizing
$z$ into $S$. For every $\sigma$ there must exist a conjugator $n$ from
$\sigma z$ to $z$ such that $p(n)$ carries $S$ to itself with an action
$r_\sigma$ satisfying the displayed equality.

`RegularWeylReductionStatement` says that this existence assertion implies
`AdmissibleWeylTwistStatement`. The formulation is derived from the
Steinberg quotient argument. Individual conjugators suffice to give a
stable class, and the centralizer condition controls the ambiguity in
choosing them. Neither a choice of lifts forming a cocycle nor a rational
point in the given class is part of the premise.
