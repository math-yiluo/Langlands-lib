# Sign variation on a fixed translate

This module derives a sign identity for the translated torus sum of
`SliceFixed` in the setting of Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8. Let $b$ represent $w$, normalize
$T$ and commute with a torsion base point $t$. For $z,v\in T$ with
$b^{-1}zb=vz$ and $v^2=1$, `SliceSpectrum.weyl` proves

$$
\epsilon_{P_{tz^2}}(w)=\epsilon_{P_t}(w)\eta_t(v),
$$

where $\eta_t$ is `SliceSpectrum.parity`. The signs are cast to $\mathbb C$.

For $y$ fixed by $b$, a positive root $a$ of the centralizer of $ty$
contributes a minus sign precisely if $-wa$ is another such positive root.
The label attached to $a$ is $(a,a(y))$. `factors` counts these minus signs
by the positive paired labels at $t$ with $-wa$ positive and $a(y)=\lambda$.
The inverse label occurs by transporting the root $-wa$ back using $w^{-1}$.

Put $J(1)=1$ and $J(u)=1-u$ otherwise. For $x,\lambda\ne0$ define

$$
F(\lambda,x)=\frac{J(x^2/\lambda)}{xJ(1/\lambda)}.
$$

This is always nonzero. Multiplication of $x$ by a square root of unity
multiplies $F$ by that scalar. Inverting both arguments changes its sign
exactly when one of $x^2=\lambda$ and $1=\lambda$ holds and the other
fails. These are `adjust_mul` and `adjust_inv`. Apply them with $x=a(z)$
to compare sign factors at $tz^2$ and $t$. Multiplication over the paired
labels cancels the product of $F$ by `SliceSpectrum.permute`, leaving the
character $\eta_t(v)$.
