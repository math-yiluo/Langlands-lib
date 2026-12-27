# Stable translation in the enlarged group

Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2,
pp. 513–515, uses changes of representative by the enlarged stable
group. This module proves that these preserve the transporter equations
in `AdelicPrenorm`. Write \(B=\overline F\otimes_F\mathbb A_F\), let
\(i_1:I_1\to H\) denote the enlarged stable inclusion and put
\(Q=j(\Delta q)\).

## Two identities on the stable group

`stable_geometric_factors` splits a point of \(i_1(I_1(\overline F))\)
as \(z(w)j(a)\) with \(a\in I_q\). Indeed, the multiplication map from
the added torus and the original group is surjective and locally of
finite presentation. The geometric point lifts by `exists_affinePoint_lift`.
The torus image lies in \(i_1(I_1)\), so the remaining factor does too.
Restriction along \(j\) and geometric base change of the stable model
then put \(a\) in \(I_q\).

The stable centralizer lies in the full twisted centralizer by
`Centralizer.stable_le_full`. This gives \(aq=q\theta^*(a)\) on
geometric points. Also \(a\) commutes with each \(b\in Z(J_q)\) by
`QuasiSplitChart.commute_I_of_centerJ`. The added torus is central
and fixed by the enlarged twist. Thus both identities hold in the
enlargement on geometric points.

`wide_intertwine` passes identities \(f(t)b=b g(t)\) from geometric
points to geometric adelic points. Over \(\overline F\), the source
is smooth and hence reduced, and the target is affine and separated.
Apply `hom_ext_rationalPoints` to the two morphisms and evaluate their
equality over \(B\). This proves `stable_mul_constant` and
`commute_stable_point`, giving for \(v\in I_1(B)\)

\[
i_1(v)Q = Q\theta_1(i_1(v)),\qquad
i_1(v)j(\Delta b) = j(\Delta b)i_1(v).
\]

## Change of representative

`isTransporter_stable_mul` applies the first identity to the twisted
conjugacy equation for \(i_1(v)x\). For the discrepancy, write that of
\(x\) as \(j(\Delta b_\sigma)i_1(d_\sigma)\). The second identity
shows that the new discrepancy is

\[
j(\Delta b_\sigma)i_1(vd_\sigma\sigma(v)^{-1}).
\]

`AdelicCoefficient.exists_open_fix` supplies an open subgroup fixing
\(v\), so its orbit map is locally constant. This gives the required
local constancy of the new stable factor.
