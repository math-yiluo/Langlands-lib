# Integration on a split trace slice in SL₂

Take a nontrivially normed locally compact ultrametric field $F$ with additive
Haar measure $\mu$. Let $C(b,a,z)$ denote `traceCell` with first parameter
`torusParameter b`, and let $f$ be a measurable extended nonnegative function
on the group. The function `traceSlice` integrates over the upper entries at
fixed trace,

$$S_f(z)=\int_F |b|_F^{-1}\int_F f(C(b,a,z))\,d\mu(a)\,d\mu(b).$$

Here $|\cdot|_F$ is the normalized Haar scaling absolute value. This function
of $z$ is measurable by joint measurability of the coordinates and Tonelli.

For $\gamma=\operatorname{diag}(u,u^{-1})$, put $e=u-u^{-1}$ and
$z=u+u^{-1}$. Let $P_\gamma(x,y)$ denote `splitConjugacy` evaluated at
$\gamma$ and `gaussQuotient (x,y)`. The formula `lintegral_gauss_orbit` is

$$|\operatorname{discriminant}(\gamma)|_F
\int_{F^2} f(P_\gamma(x,y))\,d(\mu\times\mu)(x,y)=|e|_F S_f(z).$$

If $e=0$ both sides vanish. Otherwise `gaussQuotient_eq_traceCell` identifies
$b=-ey$ and $a=u-bx$ for almost all $y$. At fixed $b\ne 0$ the affine
substitution for $x$ gives the factor $|b|_F^{-1}$ by translation invariance
and `lintegral_mul_field`. The substitution for $y$ gives $|e|_F^{-1}$ and
the discriminant is $-e^2$.

For any diagonal Haar measure $dt$, `lintegral_gauss_split` integrates this
identity over $\gamma$ with measure $dt$. The result is twice the integral of
$f(\operatorname{traceCell}(t,a,z))$ in $d\mu(a)\,dt\,d\mu(z)$ with $z$
restricted to `splitTraces`. Indeed `exists_lintegral_diagonal` gives the same
scalar $k$ in $dt=k|u|_F^{-1}d\mu(u)$ and in the upper right entry measure
$k|b|_F^{-1}d\mu(b)$. The factor $|e|_F/|u|_F$ in the first integration is
precisely the trace Jacobian in `lintegral_fieldTrace`, yielding multiplicity
two. All identities allow infinite nonnegative integrals.
