# Volume of the elliptic entry region

For the group $G=\mathrm{SL}_2(F)$ over a locally compact nontrivially normed
ultrametric field, fix a Haar measure $dg$ and the Cartan ball $B_T$ of radius
$R=e^{|T|}$. Write $a,c$ for the entries of the first column. The internal
set `signRegion` imposes the conditions $x\in B_T$ and
$\min(\|a-1\|,\|a+1\|)\le\varepsilon$. Adding $\|c\|\le\varepsilon^4$
gives `ellipticBox` from `SLTwoEllipticEntries`. For $0<\|b\|<1$ and
$\varepsilon=\|b\|^{n+1}$, `measure_ellipticBox_le` gives

$$
 dg(\operatorname{ellipticBox}(R,\varepsilon))
 \le |(b^{n+1})^4|_F\, 2\cdot 2^{-n} dg(B_T).
$$

Here $|\cdot|_F$ denotes the scaling factor of additive Haar measure.
The estimate follows from two applications of `translate_bound`, a direct
Tonelli argument. If $f(u)x\in S$ for an allowed parameter $u$ implies
$x\in D$, and for each such $x$ the fraction of allowed parameters producing
membership in $S$ is at most $r$, then $dg(S)\le r\,dg(D)$. Indeed, for each
fixed parameter the section in $x$ has measure $dg(S)$ by left invariance.

1. Average over `lowerShear` with parameter $u$ in the unit ball. The Cartan
   radius and $a$ are unchanged. The sign condition forces $\|a\|=1$.
   The entry $c$ becomes $c+ua$, so allowed parameters lie in the ball of
   radius $\varepsilon^4$ centered at $-c/a$. Translation invariance and
   additive Haar scaling give the first factor.
2. Average over diagonal units using the normalized torus measure of
   `SLTwoSlice`. Again the radius is unchanged. If $a=0$ neither sign is
   possible. Otherwise the admissible multipliers for each sign are contained
   in a translate of `diagonalBall` of `SLTwoGapLog`. Its measure is at most
   $2^{-n}$. Taking the union gives the other factor, allowing overlap.
