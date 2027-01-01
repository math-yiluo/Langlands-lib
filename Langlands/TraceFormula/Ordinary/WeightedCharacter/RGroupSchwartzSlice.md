# Partial evaluation of central Schwartz functions

`CentralSchwartz.Product` uses the central Schwartz space on $G\times H$
with majorant $(x,y)\mapsto\Xi(x)\Upsilon(y)$, height
$(x,y)\mapsto\sigma(x)+\delta(y)$ and character $\zeta\times\eta$ on
$Z\times Y$. The groups are topological groups admitting compact open
subgroups, the majorants are positive and the heights are nonnegative.
`CentralSchwartz.tensor` bundles the elementary tensor $(x,y)\mapsto f(x)g(y)$
using `tensor_mem_centralSchwartz` from `Ordinary.Products`.

`CentralSchwartz.SliceStatement` asserts the existence of the partial
evaluation map $S$ for arbitrary continuous complex-linear functionals
$l$ on the second central Schwartz space. Every slice $y\mapsto F(x,y)$
belongs to that space, and
$$
(S(l)F)(x)=l(F(x,\cdot)),\qquad S(l)(f\otimes g)=l(g)f.
$$
The map $S$ is linear in $l$. For each fixed $l$ the map $S(l)$ is
continuous and complex-linear from the product space to the first central
Schwartz space. There is no topology imposed on the parameter $l$ here.

This is an internal analytic consequence of the compact open levels and
weighted seminorms of `CentralSchwartz`. It gives a way to pair two
continuous character distributions on the two copies in Arthur, *A stable
trace formula III*, §6. The special case $H=G$, $\eta=\zeta^{-1}$ allows
the conjugated second test there. For the estimate, the two factors
$(1+\sigma(x))^r$ and $(1+\delta(y))^s$ together are bounded by
$(1+\sigma(x)+\delta(y))^{\max(r,0)+\max(s,0)}$. On each fixed compact
open level, continuity of $l$ bounds it by a finite family of seminorms,
so the estimate applies also after evaluating the second variable.
