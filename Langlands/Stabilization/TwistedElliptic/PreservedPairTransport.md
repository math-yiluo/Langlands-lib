# Comparing two preserved Borel pairs

Let $F$ be a number field, $(G^*,\theta^*)$ a quasi-split chart and $q$
a semi-special geometric point. Take Borel pairs $P,Q$ over the algebraic
closure preserved by $\operatorname{Int}(q)\theta^*$ and $\theta^*$,
respectively. Assume that the groups $T,U$ of geometric points of their
respective tori are Galois stable.

`PreservedPairTransportStatement` gives a geometric point $y$ with
$$
y^{-1}q\theta^*(y)\in U,\qquad yUy^{-1}=T.
$$
For every $\sigma\in\operatorname{Gal}(\bar F/F)$ the element
$n=y^{-1}\sigma(y)$ normalizes $U$ and $n^{-1}\theta^*(n)\in U$.
Thus its Weyl class is fixed by the twist.

This internal step toward the elliptic representative in
`EndoscopicPairStatement` uses Borel pair conjugacy. The discrepancy
$q\sigma(q)^{-1}$ of a semi-special point lies in the centre of $J_q$,
which is contained in $T$ by the preserved torus argument in
`PreservedPairCentre`. This permits the comparison of the twisted point
with its Galois conjugates even when $q$ is not rational.
