# Differentiating an operator with a frequency twist

Let $H=G(\mathbb A_F)$ for an affine smooth group over a number field and let $\rho$ act isometrically on a complex Hilbert space, with almost everywhere strongly measurable orbits for Haar measure. Let $\chi$ be a circle character whose complex realization is almost everywhere strongly measurable. For an integrable function $f$ and $z\in\mathbb C$, `shiftedAction` is the bounded integrated action
\[
 T(f)v=\int_H z\chi(g)f(g)\rho(g)v\,dg.
\]
The scalar accommodates a phase at a chosen origin as well as a measure normalization. Write $a$ also for the full adelic point with infinite part $a$ and finite part one. Then `twistedOrbit` is $C_{y,w}(a)=\chi(a)\langle y,\rho(a)w\rangle$, linear in $w$.

For a compactly supported adelic test, `orbitD_shiftedAction` proves at every infinite point
\[
 D_X C_{y,T(f)v}=C_{y,T(\partial_X f)v}.
\]
Here $D_X$ differentiates at the identity in $t$ with argument $at$, and $\partial_X f$ differentiates $t\mapsto f(t^{-1}g)$ there. The character stays on the orbit side. This is a differentiation step for the elliptic operator used in Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, proof of Theorem 11.1 near (11.1). The identity with general $\chi$ and $z$ is derived here. It assumes no Casimir eigenvalue formula.

The proof takes a measurable representative $c$ of $g\mapsto z\chi(g)\langle y,\rho(g)v\rangle$. The norm bound $|z|\|y\|\|v\|$ gives local integrability. For each fixed $a$, left translation preserves null sets, so $\int f(g)c(ag)\,dg$ equals $C_{y,T(f)v}(a)$ by multiplicativity and commuting the bounded linear functional $w\mapsto\langle y,\rho(a)w\rangle$ with the integral. Applying `adelicRightConvolutionDifferentiation` and the same identity for the differentiated test proves the formula.
