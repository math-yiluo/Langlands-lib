# Trace coordinates and Haar measure on SL₂

Write $t=\operatorname{diag}(b,b^{-1})$ for a point of the diagonal torus.
The map `traceCell` sends $(t,a,z)$ to the unique element of $\mathrm{SL}_2(F)$
with upper right entry $b$, upper left entry $a$ and trace $z$. The determinant
condition determines the remaining entry since $b\ne 0$. The construction uses
`gaussCell` followed by right multiplication by the signed permutation matrix
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.

For a diagonal element $\gamma$ with first eigenvalue $u$, conjugation by the
representative of `gaussQuotient (x,y)` gives these coordinates whenever
$b=(u^{-1}-u)y$ is nonzero. Then $a=u-bx$ and $z=u+u^{-1}$ by
`gaussQuotient_entries`. This identifies the coordinates needed to compare
split conjugacy with group integration.

Suppose the Gauss coordinate measure for group Haar $dg$ equals
$c\,dt\,d\mu\,d\mu$, with $dt$ diagonal Haar and $\mu$ additive Haar.
`map_traceCell` proves that the same product with the same coefficient pushes
forward to $dg$ along `traceCell`. Indeed the signed column swap converts the
Gauss parameters $(x,y)$ into $(a,z)=(-y/b,bx-y/b)$. For fixed $b$ the
transformation factors as $L(1)U(-1/b)L(b)U(-1/b)$, using lower and upper
unipotent shears on columns. Each shear preserves product measure by translation
in one variable. Applying this identity over the torus, `map_gaussCell` and
right invariance give the result. This derives the formula from the Gauss
coordinate construction without a Jacobian theorem on the group.
