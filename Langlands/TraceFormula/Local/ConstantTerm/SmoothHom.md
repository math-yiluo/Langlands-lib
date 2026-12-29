# Smoothness of continuous homomorphisms

`Flow.smooth_hom` proves automatic smoothness of a continuous homomorphism
$\varphi:G\to M$ between Hausdorff real Lie groups modeled on
finite-dimensional normed spaces. This supplies the smoothness hypotheses
for [ArchLevi.testMap](ArchTestMap.md), where the chart data give continuous
homomorphisms.

For the entire tangent space at the identity of $G$, use the ordered
product $p$ of the one-parameter subgroups attached to a basis from
[BoundarylessConjugationSlice](../../../Geometry/Manifold/BoundarylessConjugationSlice.md).
Composing each factor with $\varphi$ gives a continuous one-parameter
subgroup of $M$, hence a smooth one by [Flow.smooth](ContinuousFlow.md).
By multiplicativity, $\varphi\circ p$ is the ordered product of those
smooth maps in the basis coordinates.

At zero the differential of $p$ is the inclusion of the top subspace,
a linear isomorphism. Use the local inverse function argument of
[ExponentialConjugationSlice](../../../Geometry/Manifold/ExponentialConjugationSlice.md)
and [local descent](../../../Geometry/Manifold/LocalDiffeomorphDescent.md)
to deduce smoothness of $\varphi$ at $p(0)=1$. At an arbitrary $g$, the
formula $\varphi(x)=\varphi(g)\varphi(g^{-1}x)$ then gives smoothness by
left translation.
