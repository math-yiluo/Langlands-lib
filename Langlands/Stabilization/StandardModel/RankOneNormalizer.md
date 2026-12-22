# Monomial representatives in every component

`RankOneBlock.normalizerRep` gives the two coset representatives for the
rank-one Weyl sum of Arthur, *The Endoscopic Classification of
Representations*, §4.5, pp. 207–209, (4.5.11)–(4.5.13), and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135, (5.7.12)–(5.7.15).
The calculation applies to either degree in `RankOneBlock`.

An element of $\mathrm{SL}_2$ maps into the torus precisely when it is
diagonal. Indeed, equality of the polynomial readouts with those of a
diagonal element forces $a^e\ne0$, then $a^{e-1}b=a^{e-1}c=0$.
Now take a lift of a normalizing element in the neutral group. It must
conjugate $\operatorname{diag}(2,1/2)$ to a diagonal matrix. Equating
entries shows that the lift is diagonal or antidiagonal. In the second
case it is the product of the reflection with a diagonal element, where
the reflection has rows $(0,-1)$ and $(1,0)$. Its image acts by inversion,
so cannot belong to a commutative subgroup containing the torus. This
also proves maximality among tori in the neutral group.

For the component of $g$, choose a representative $s$ commuting with
the connected image. Translate the two representatives by $s$. For any
normalizing element $x$ in that component, $xs^{-1}$ is in the neutral
group and hence equals $s^{-1}x$. Applying the previous classification
gives completeness. The reflection lies outside the torus, which gives
uniqueness of the representative modulo the torus.
