# Smooth elliptic eigenspaces

This module derives the symmetry properties needed for a spectral resolution of the sum of squares in `NormOneEigenrow`. The motivation is the use of the positive operator in Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, Theorem 11.1, around (11.1). The argument works for any finite family of real directions $X$ and any isometric complex representation $\rho$ of the adelic group. It uses only the smoothness and eigenvalue identities on matrix coefficients.

## Symmetry at the identity

If $f(a)=\overline{g(a^{-1})}$ and both functions are smooth, `orbitD_twice_star` proves
\[
 D_Y^2 f(1)=\overline{D_Y^2 g(1)}.
\]
Use a closed matrix realization to take a smooth one-parameter subgroup $c$ tangent to $Y$. The invariant derivative along $c(t)$ is the real derivative of the restriction. Apply this twice and use $c(-t)=c(t)^{-1}$. The two minus signs from differentiating the reflection cancel and complex conjugation commutes with the real derivative.

For $f(a)=\langle x,\rho(a)y\rangle$ and $g(a)=\langle y,\rho(a)x\rangle$ on the infinite adelic group, preservation of inner products gives the required involution identity. Subtracting the sum of the second derivatives from the value at the identity proves `SmoothEigenrow.pairing`
\[
 s\langle x,y\rangle=\overline t\langle x,y\rangle
\]
for smooth rows at scalars $s,t$. Taking $x=y\ne0$ shows $s=\overline s$. It follows that different scalars give orthogonal rows, including when one vector is zero.

## The subspace

`smoothEigenblock` is the complex submodule of all smooth rows at the prescribed scalar. The invariant derivative is additive and complex linear on smooth functions and preserves smoothness. Applying these facts twice gives complex linearity of the elliptic functional. Addition of rows then preserves the relation. Multiplication of the row by $a$ multiplies the coefficient and the right side by $\overline a$, which proves stability under scalar multiplication. `smoothEigenblock_orthogonal` gives pairwise orthogonality of these submodules. Density, closedness and finite dimensionality are separate questions.
