# Displacement on the radical of the neutral centralizer

`ArthurRadicalJacobianStatement` concerns the base parabolic in the data
of `ArthurPositionStatement`, with the same adjoint weight hypothesis.
Write $p=u s$ for the given Jordan decomposition, $N$ for the radical,
$K$ for the rational points of the neutral ambient centralizer of $s$,
and $U=N\cap K$, viewed inside $K$. Then $U$ consists of all points of $N$
fixed by the twisted action of $s$.

For $t$ sufficiently close to $1$ off the root walls, put $y=\mathrm{cen}(t)p$
and let $b$ be the embedded Levi element $\mathrm{cen}(t)u$. The twisted
action of $y$ on $N$ has only the identity as fixed point. Its inverse
Lie action $B$ on $\operatorname{Lie} N$ preserves the fixed space $S$ of
the Lie action of $s$. Put
\[
 d=|\det(1-B|_S)|_F
\]
with the residue-normalized absolute value. This number is positive.
The map $n\mapsto b^{-1}n^{-1}b n$ is a continuous measurable equivalence
of $U$ with itself and sends every left Haar measure $dn$ to $d^{-1}dn$.

This is the change of variables in Arthur, *The local behaviour of weighted
orbital integrals*, §6, p. 251, between (6.2) and (6.4) for the full group,
adapted to the perturbation of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2 (2), pp. 185–186. The formulation comes
from general position, connectedness of the unipotent fixed group in
characteristic zero, and restriction of the filtered exponential coordinates
of `LeviCoordinates.expCoordinates` to $S$. The determinant here is intrinsic
to the radical. This statement does not identify it with a discriminant factor
or assert convergence of the corrected sum.
