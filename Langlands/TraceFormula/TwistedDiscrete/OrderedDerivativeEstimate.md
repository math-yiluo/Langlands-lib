# Ordered derivatives on one compact type

Müller and Wakatsuki, [arXiv 2607.18870v3](https://arxiv.org/abs/2607.18870v3), §8 p. 12 and §11 p. 16 after (11.2), use an ordered product with one adjacent derivative per projected basis vector. The source is `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`.

In `orderedDerivative` the base block is $E$. The $i$th factor is
$$
 L_i(x) M_i'(\mathrm i s_i(x)) R_i(x),
$$
where $R_i$ goes from $E$ to the block for $P'_i$ and $L_i$ from that for $P_i$ to $E$. The derivative is complex differentiation in the one root coordinate, evaluated on the imaginary axis. To recover the source product one takes the standard connecting operators, so $R_i L_{i+1}$ combines by the cocycle law, and multiplies **outside** by the projected covolume divided by $m!$. The list product puts the first factor on the left. The empty list gives the identity, also on the zero space.

`OrderedDerivativeEstimateStatement` states the operator norm continuity and bound by the product of derivative norms. Its hypotheses are continuity of the coordinates, the outer maps and the derivatives along the imaginary axis, and contractivity of the outer maps. These suffice by continuity of composition and submultiplicativity even for different source and target spaces. The statement does not establish holomorphy, the cocycle, or preservation of the underlying types. This file states the estimate without proving it.
