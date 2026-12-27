# Elliptic action along the archimedean flows

Given an adelic point $g$ and a real one-parameter subgroup $c$ of the
archimedean group, `adelicFlowPath` is the curve $s\mapsto g\,c(s)$ with
$c(s)$ embedded at infinity. If $c_i$ are smooth one-parameter subgroups
with prescribed tangent vectors $X_i$, `sliceEllipticAction_flow` gives
$$
  L\varphi(g)=\varphi(g)-\sum_i \left.\frac{d^2}{ds^2}
    \varphi(g\,c_i(s))\right|_{s=0}
$$
for the action of $1-\sum_i X_i^2$ on any smooth adelic function.

The proof writes the curve in the infinite slice at the finite component
of $g$. The equivalence between plot and manifold smoothness makes the
composite a smooth complex-valued function on the real line. The derivative
along the one-parameter subgroup is the invariant directional derivative
at every point of the curve. Applying the same formula to this smooth
derivative gives the second derivative at zero. The real generator formula
for the plot-smooth enveloping action then identifies each square in the
operator with this second derivative. This supplies the individual curve
calculations needed for the radial chain rule.
