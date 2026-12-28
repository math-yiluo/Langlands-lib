# Full dual torus coordinates for a Weil class

Write $r:T_{\rm sc}\to T$, $v:T\to V$, and $i:V\to T$ for the
maps of the twisted torus resolution, with $iv=1-\theta$.
For a total Weil cocycle $(a,b)$, `TorusDual.FullLift` records $d$
and $u_w$ in the full dual torus satisfying
$$
r^*d=b^{-1},\qquad i^*u_w=a_w.
$$
The inverse implements the convention in `TorusDual.relativePair`.
The cocharacter map of $r$ is injective by `EndoscopicTorus.r_injective`,
so extension of complex unit characters gives the required $d$.
Restriction along the closed subgroup $i$ is surjective by
`pull_surjective`. Choose $u_w$ pointwise. Continuity of $a$ is part
of the total cocycle condition. No continuity of the choices $u_w$
is asserted.

## Multiplication and the twist

By the cocycle law for $a$, the product
$u_w\,w(u_v)\,u_{wv}^{-1}$ restricts trivially along $i$.
By `norm_iff` it belongs to the image of the dual norm.
The factor
$$
c_w=d\,w(d)^{-1}\,(v^*a_w)^{-1}
$$
satisfies $d\,\theta^*u_w=c_w\,u_w\,w(d)$ by `pull_difference`.
Its restriction along $r$ is trivial by the second equation of the
total cocycle. This is the centrality criterion of `sc_iff`.
Equivariance of $v^*$ and the first cocycle equation show that
$c_{wv}=c_w\,w(c_v)$. For a continuous Weil projection over a number
field, every cocharacter coordinate of $c$ is continuous by continuity
of the coboundary of $d$ and regularity of $a$.

## Geometric normalization

`exists_fullLift` specializes this construction to the character of
an elliptic endoscopic pair at a level splitting the three tori
$U_{\rm sc},T_{\rm sc},V$. Lifting its absolute Weil class through
the quotient and applying `characterClass_restrict` gives
$j^*r^*d=\kappa^{-1}$ for the induced geometric point $\kappa$.
These are torus coordinates. Their realization in an ambient matrix
group and comparison with a specified central cocycle require further
data.
