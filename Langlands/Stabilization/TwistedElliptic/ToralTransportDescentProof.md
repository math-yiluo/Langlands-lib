# Toral descent of a geometric representative

`toralTransportDescent` proves `ToralTransportDescentStatement`. For a
special point $q$, `ToralCentralDescent.of_special` supplies $b\in Z(J_q)$
for each $\sigma$ with
$$
 \sigma(q)=z_\sigma b^{-1}q\theta^*(b).
$$
Put $r=d^{-1}q\theta^*(d)$ and $v=d^{-1} b d$. Since $I_q\subseteq J_q$,
the element $b$ centralizes $I_q$. Conjugating this commutation relation
by $d$ shows that $v$ centralizes $I_r$. The torus contains $r$, so
`EndoscopicTorus.mem_range_of_centralizes_I` puts $v$ in the torus.
`ToralObstruction.center_iff` then puts $v$ in $Z(J_r)$ using the original
commutation relation for $b$.

The discrepancy $u_\sigma=d^{-1}\sigma(d)$ is toral by hypothesis. Take
$a_\sigma=v u_\sigma$. This is a torus element with
$a_\sigma u_\sigma^{-1}=v$. Applying $\sigma$ to $r$, substituting the
formula for $\sigma(q)$ and commuting the central element $z_\sigma$ past
$\sigma(d)^{-1}$ gives
$$
 \sigma(r)=z_\sigma a_\sigma^{-1}r\theta^*(a_\sigma).
$$
This is `ToralDescent`. Applying `EndoscopicTorus.rational_of_descent`
with `endoscopicTorusGeometric` gives the rationality of the conorm.
