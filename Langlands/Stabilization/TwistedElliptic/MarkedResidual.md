# The kernel of restriction to the fixed torus

Let $f:R\to S$ be a map of tori and use the continuous total complex of `MarkedClass`. Its dual differential is $f^*$. A cycle $(a,b)$ satisfies $f^*a(w)=b^{-1}w(b)$. The subgroup `residualCycles` consists of cycles with $b=1$, so it encodes continuous crossed homomorphisms into $\ker f^*$ with continuity in each cocharacter coordinate. The map `residualMap` takes their total class.

For cycles with the same vertex, `classOf_eq_iff_residual` expresses equality of classes as the existence of a single $t\in\ker f^*$ with
$$ a(w)^{-1}a'(w)=t^{-1}w(t) $$
for all $w$. Indeed, the vertex of the quotient is one, so the vertex equation for a boundary is precisely $f^*t=1$. Applied to the identity cycle, this describes the kernel of `residualMap`.

Now take the endoscopic complex $f=v\circ r:T_{\rm sc}\to V$ over a number field and a continuous projection of the acting group to the absolute Galois group. By `TorusDual.pull_fixed_iff` in `MarkedFixedRestriction`, a vertex trivial on the fixed torus has the form $f^*t$. Multiplying by the inverse boundary of $t$ kills the vertex. This is still a continuous cycle by `boundary_mem`. Conversely every cycle with trivial vertex restricts trivially. Thus `residualMap_range` identifies the image with the kernel of `fixedRestriction`, and `residualEquiv` gives the resulting first isomorphism theorem for continuous cohomology.

If the map on integral cocharacters is surjective, every point of $\ker f^*$ is trivial by evaluation. In this case fixed restriction is injective. For a finite order action on the ambient lattice, the surjectivity follows from vanishing of `imageProjection` by `PairTateOrbit`. No vanishing of this projection is assumed in the kernel calculation.
