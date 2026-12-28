# Evaluations of Levi central operators

Let $M$ be a connected reductive group, $X$ a set, and $v_x$ a smooth
function on $M(F_\infty)$ for each $x\in X$. Write $D$ for the enveloping
center action. `leviCenterValues` is the complex-linear map
$Ψ(z)(x)=(D(z)v_x)(1)$.

Suppose that maps $j_m:X\to X$ satisfy $j_1(x)=x$ and
$v_{j_m(x)}(n)=v_x(nm)$. If the range of $Ψ$ is finite dimensional,
`exists_positive_evaluation_mem_range` shows that each point in the positive
split component is represented by an infinite point $m$ for which
$x\mapsto v_x(m)$ belongs to that range. In the application $X$ consists of
adelic group points and the slices restrict a function to left Levi orbits.

The proof uses `exists_smooth_splitComponentRay` for the logarithm of the
given point. Injectivity of the positive logarithm identifies the point at
time one. Right translation commutes with the center action, so along the
resulting one-parameter subgroup $c$ we have
$Ψ(z)(j_{c(t)}(x))=(D(z)v_x)(c(t))$. By `centralCurveEnveloping` the
tangent gives a central generator $w$. Differentiating this equality gives
$Ψ(wz)(j_{c(t)}(x))$ as the derivative. The finite-dimensional flow argument
`comp_mem_range_of_derivative` for $z=1$ and $t=1$ gives the claim.
