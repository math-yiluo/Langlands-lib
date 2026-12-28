# Centrality of the defect on the stable cover

This is a cochain computation for the discrepancy in the proof of
Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem
IV.2.2, pp. 514–515. It uses the enlargement and the cover coordinates
of [CriterionCover](CriterionCover.md).

Write $B=\bar F\otimes_F\mathbb A_F$, $H$ for the enlargement, $I_1$
for its stable subgroup and $Z$ for the **scheme centralizer** of $I_1$
in $H$. Let $\pi:C_I\to H$ be `P.stableCover` and denote diagonal
extension of points by $\Delta$. Write $\iota=j\Delta$ for
`P.constantPoint`.

## Choosing lifts

`exists_geometric_stable_lift` starts with a diagonal point of $H(B)$
which belongs to the image of $I_1(B)$. Closedness of the inclusion
and `RationalGeometric.diagonal_of_map` give a geometric preimage in
$I_1$. The local lifting property modulo $Z$ and
`RationalGeometric.geometric_lift` now give $l\in C_I(\bar F)$ with
$h\pi(\Delta l)^{-1}\in Z(B)$.

For a cover reduction $C$, its `stable_eq` expresses
$\iota(c_\sigma)$ as a product of stable torus points and a Galois
translate of such a point. Hence this diagonal point is in the required
image. In `exists_lift_c` choose one lift per value of $c$ and extend
this choice by $1$ outside the range. Composition with the locally
constant $c$ gives a locally constant $l$.

## Comparing defects

Put $a_\sigma=x\iota(u_\sigma)\sigma(x)^{-1}$ for any $x\in H(B)$.
Its defect $a_\sigma\sigma(a_\tau)a_{\sigma\tau}^{-1}$ is the image of
the central defect of the inner form. Indeed the two middle copies of
$\sigma(x)$ cancel, and the outer conjugation by $x$ fixes this image.
In particular the defect belongs to $Z(B)$.

Suppose $m_\sigma\in C_I(B)$ and $a_\sigma\pi(m_\sigma)^{-1}\in Z(B)$.
The same membership holds after applying Galois. Each error factor
commutes with every projected cover point. In the notation
$(a,b,c)=(a_\sigma,\sigma(a_\tau),a_{\sigma\tau})$ and
$(X,Y,W)=(\pi(m_\sigma),\sigma(\pi(m_\tau)),\pi(m_{\sigma\tau}))$,
`defect_product` uses

$$
XYW^{-1}=(bY^{-1})^{-1}(aX^{-1})^{-1}(abc^{-1})(cW^{-1}).
$$

This puts the projected defect in $Z(B)$ without requiring $Z$ to be
commutative or normal in $H$. The stable part of `enlargementCoverKernel`
then puts the defect of $m$ in the scheme center of $C_I$ on $B$-points.
This proves `central_defect_of_discrepancy`.
