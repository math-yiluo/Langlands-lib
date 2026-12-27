# Returning to the original group

This is a calculation for Labesse, *Stable twisted trace formula,
elliptic terms* (2004), IV.2, pp. 513–515. The enlargement in the
definition of the obstruction allows a transporter outside the image
of the original chart group. The degree-zero equation of
`Factorization.HasDiagonalDefects` suffices to remove this freedom by
stable translation.

Write \(B=\overline F\otimes_F\mathbb A_F\) and \(\Delta\) for extension
from \(\overline F\) to \(B\). Use \(t\in T_1(B)\) for the torus
coordinate, \(t'\in T(B)\) for the coordinate in the original ambient
cycle, and \(v_0\in V(\overline F)\) for their geometric difference.
The equation is
\[
v_1(t)=v(t')\Delta v_0 .
\]
In `exists_torus_correction`, `TorusResolution.geometricExact` lifts
\(v_0\) to \(t_0\in T(\overline F)\). The kernel equality in
`Enlargement.quotient` on the test scheme \(\operatorname{Spec} B\)
then supplies \(a\in S_1(B)\) satisfying
\[
t=s(a)\operatorname{incl}(t'\Delta t_0).
\]
The kernel equality suffices here. The argument only lifts points of
the quotient over the algebraic closure.

Write \(A\) for the image of \(a\) in \(H(B)\) and \(\pi\) for
`ambientCover`. By `stableTorus_mem`, \(A\in i_1(I_1(B))\).
Since \(x=\pi(X)t\), the corrected point is
\[
A^{-1}x=(A^{-1}\pi(X)A)\,j(t'\Delta t_0).
\]
Both factors belong to the image of \(j\). The first uses `normal_j`,
and the second uses compatibility of the torus inclusions. This proves
`Factorization.corrected_mem_range`.

For `normal_j`, `local_factors` pulls back the fppf multiplication map
from the product of the added central torus and the original group.
On that cover conjugation reduces to conjugation by the second factor.
Membership in the represented subgroup descends since the inclusion is
monic. The same splitting proves `commute_constantPoint` for a central
geometric point, by checking commutation after pullback. Finally
`project_ambient_conj` projects the local equality defining a lifted
conjugation. The two possible conjugators differ by a central element,
and equality descends along the cover.
