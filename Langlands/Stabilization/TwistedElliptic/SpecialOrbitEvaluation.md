# Evaluating special transporters over a field

This part of the stable refinement argument compares the special cochain
of an $L$-pair with an adelic transporter and passes to the test field
used for inertia. Write $q=A.\mathrm{point}$, $r=B.\mathrm{point}$ and
$y^{-1}q\theta^*(y)=r$ as in `SpecialOrbitCodes`.

## Discrepancy before evaluation

Let $x$ be the enlarged transporter and put
$\Delta_\sigma=xj(u_\sigma)\sigma(x)^{-1}$, using diagonal images of
geometric points. The descent assertion in `SpecialRational` gives a
cochain $b$ in the centre of $J_r$ with $b_\sigma^{-1}\Delta_\sigma$
in the enlarged stable group and with the prescribed descent at $r$.
By `LPair.special_decomposition`, $B.a(\sigma)=cz$ with $c\in I_r$
and $z$ central in $J_r$. Comparing descent and using that $c$ fixes $r$
shows that $zb_\sigma^{-1}$ fixes $r$. The special centre theorem puts
this element in $I_r$, hence also $B.a(\sigma)b_\sigma^{-1}\in I_r$.
The central cochain commutes with enlarged stable points. It follows
that $\Delta_\sigma j(B.a(\sigma))^{-1}$ is an enlarged stable point.

## Removing the central enlargement

Evaluate the geometric adelic algebra in an algebraically closed field
$E$ with automorphism $\tau$ compatible with $\sigma$. Write the same
letters for evaluated points. Surjectivity and local finite presentation
of the central product map give $x=zj(t)$ over $E$ with $z$ in the
central factor. The twist fixes $z$, and $j$ is injective. The transporter
identity becomes

$$
t^{-1}r\theta^*(t)=\phi(\delta),\qquad
(yt)^{-1}q\theta^*(yt)=\phi(\delta).
$$

Both $z$ and $\tau(z)$ lie in the enlarged stable group. Removing them
from the evaluated discrepancy and using the restriction of this group
along $j$ gives

$$
t u_\sigma\tau(t)^{-1}B.a(\sigma)^{-1}\in M.i(M.I(E)),
$$

where $M$ is the stable model at $r$.

## Returning to geometric points

Assume $\sigma$ fixes $q$ and that $u$, the central descent cochain
$D.z$, and $A.a$ take their identity values at $\sigma$. The adelic chart
descent equation at $\sigma$ then agrees with the one at the identity.
Thus $g=yt$ and $\tau(g)$ carry $q$ to the same point, so
$c=g\tau(g)^{-1}$ fixes $q$. Also $A.a(\sigma)=u_\sigma$ is central.
For the discrepancy $d$ of `SpecialOrbitCodes` the preceding stable
point is exactly

$$
(y^{-1}cy)(y^{-1}d(\sigma)y)^{-1}.
$$

Consequently the geometric inertia conclusion $y^{-1}cy\in M.i(M.I(E))$
implies the same membership for $y^{-1}d(\sigma)y$. The latter point
comes from $\overline F$. `reflect_mem` uses the closed immersion $M.i$
to lift this geometric point from its membership in the image, then
`StableModel.range_onPoints` identifies the subgroup with $I_r$.
Conjugating back gives $d(\sigma)\in I_q$.
