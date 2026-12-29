# Gauss coordinates for split conjugacy on SL₂

The map `gaussQuotient` sends $(x,y)$ to the right coset of $L(x)U(y)$ modulo
the diagonal torus. In `SLTwoGaussCell` the diagonal factor is last, so the
quotient map on the Gauss cell forgets exactly this factor. Conjugating a
diagonal element is independent of the choice of representative because the
torus is commutative. For $\gamma=\operatorname{diag}(u,u^{-1})$, let
$g=L(x)U(y)\gamma (L(x)U(y))^{-1}$. Multiplication of the matrices gives
`gaussQuotient_entries`, namely

$$
 b=-(u-u^{-1})y,\qquad a=u-bx,\qquad \operatorname{tr}(g)=u+u^{-1},
$$

where $(a,b)$ is the first row of $g$.

Suppose $F$ is nontrivially normed, locally compact and ultrametric, the Haar
measure $dt$ of the diagonal subgroup gives mass one to its norm-one subgroup,
and $dq$ satisfies `IsWeilQuotient` for $dg$ and $dt$. Fix additive Haar
measure $d\mu$ on $F$. `gaussQuotient_measure` proves that if the coordinate
measure of `SLTwoGaussHaar` is $c\,dt\,d\mu(x)\,d\mu(y)$, then

$$dq=c\,(\mathrm{gaussQuotient})_*(d\mu\times d\mu).$$

Indeed `eq_sliceMeasure` in `SLTwoQuotientMeasure` computes quotient mass
by restricting $dg$ to the height slice before projecting. Apply the group
coordinate formula and integrate first over $t$. For any measurable set in
the quotient this section has mass zero if the coset lies outside the set.
Inside, its mass is one by inversion invariance and `measure_heightSlice_fiber`.
The resulting indicator integrates to the claimed pushforward.
