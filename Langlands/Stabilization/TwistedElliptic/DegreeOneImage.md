# Realizing the degree-one cokernel as an image

In the torus resolution of `EllipticIndex`, write the maps as
\[
 S_{\rm sc}\xrightarrow{f} T_{\rm sc}\xrightarrow{r} T
 \xrightarrow{v} V,\qquad vrf=1.
\]
Take geometric adelic points modulo geometric rational points on each
torus, with the discrete Galois action and continuous cochains as in
`TotalZero`. In the notation below a two-term complex starts in degree
\(-1\). The shift in Lean places its terms in degrees \(-2,-1\) and a
trivial term in degree zero.

`PairQuotient` is
\[
 Q=\mathbb H^1[T_{\rm sc}\xrightarrow{vr}V]/
   \operatorname{im}(H^2(S_{\rm sc})\xrightarrow{(f,1)}
                        \mathbb H^1[T_{\rm sc}\xrightarrow{vr}V]).
\]
`degreeOneMap` sends a class of \(\mathbb H^1[T_{\rm sc}\to T]\)
represented by \((d,b)\) to the class of \((d,vb)\) in \(Q\).
`degreeOneEquiv` identifies the cokernel of `shiftedInclusion` with the
image of this map as a group.

## Exactness

A stable cycle \((a,b,c)\) maps to \((fa,vb)\) in the pair.
Here \(a\) is a two-cocycle and \(vb=\partial c\). Dividing by
\((fa,1)\) therefore leaves the boundary of \((1,c)\).

Conversely, if \((d,vb)\) gives the identity in \(Q\), choose a
two-cocycle \(a\) and a boundary witness \((u,c)\) with
\[
 d/(fa)=\partial u,\qquad vb=vr(u)\,\partial c.
\]
The ambient cycle equation is \(\partial b=r(d)\). Consequently
\(\partial(b/r(u))=rf(a)\) and \(v(b/r(u))=\partial c\).
The stable cycle \((a,b/r(u),c)\) maps to a representative differing
from \((d,b)\) by the boundary of \((u,1)\). The cochain \(u\) is
locally constant, so the corrected cochain is also locally constant.
This proves `degreeOneMap_ker`. The first isomorphism theorem gives
the asserted equivalence.

The cokernel defining \(d(I,G)\) comes from Labesse, *Stable twisted
trace formula, elliptic terms*, IV.1, p. 511. The image description
is derived here to compare it with the dual central groups in
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4,
(6.4.1) and (6.4.13), pp. 87 and 99. This calculation does not
require ellipticity, finiteness or a duality theorem.
