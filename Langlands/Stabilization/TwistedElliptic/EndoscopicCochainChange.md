# Pullback of the ambient cocycle

Let $(1,b,t')$ be an ambient cocycle for $J$. Write $e$ and $B$ for the isomorphisms on the torus and its covering torus. Suppose the source representatives $t,a$ satisfy

$$t'=e(t),\qquad b_\sigma=B(a_\sigma)d_\sigma(\sigma t),$$

where $d$ is evaluated on geometric adeles as `dw` in `EndoscopicDisplacement`. These equations determine $t,a$ since both maps are invertible.

`pull_last` applies the target cocycle equation to $e(t)$, then uses `dw_proj` and the cover square. Injectivity of $e$ gives $\sigma t=r(a_\sigma)t$. In `pull_middle` expand $\sigma(b_\tau)b_\sigma=b_{\sigma\tau}$ using `dw_cover` and `d_cocycle`. The factors $d_\sigma(\sigma r(a_\tau))d_\sigma(\sigma t)$ combine to $d_\sigma(\sigma\tau t)$ by the last equation. Cancelling the common factors and using injectivity of $B$ gives the cocycle equation for $a$.

Local constancy of the correction maps and `AdelicCoefficient.isLocallyConstant_points` give local constancy of $u_\sigma=Z_\sigma(\sigma t)$ and $d_\sigma(\sigma t)$. The expression for $B(a_\sigma)$ and injectivity of $B$ give local constancy of $a$. This completes `pull_cycle`.

For `pull_first`, substitute $s=\sigma\tau t$ into `wide_second` and split $Z_\sigma(s)$ using $\tau t=r(a_\tau)t$. This is the first equation in `PreIndex.edge_transport_of_cochains` with primitive $u$. The defining identity for $b$ supplies the middle equation and `wide_quotient` the last. The resulting equality in degree zero is `pull_edge`.
