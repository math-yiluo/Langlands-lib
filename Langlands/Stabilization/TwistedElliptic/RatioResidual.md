# The residual Weil cocycle at an aligned twist

Use the absolute Galois action furnished by the target matrix pairing $Q$. Write $f=v\circ r$, where $r$ maps the covering torus to the ambient torus, and $i:V\to T$ for the inclusion of the image torus. The total cycle for an alignment $x$ with representatives $d,u$ has coordinates
$$ a=(w\mapsto i^*u(w),(r^*d)^{-1}). $$
Let $M$ be a full lift of another total cycle $z$. If $x$ carries the source twisted element to the twist translated by $M$, up to the ambient centre, `vertex_comparison` in `MarkedRealization` identifies the two vertices. Hence $a^{-1}z$ belongs to `residualCycles`. This constructs `residualDifference` for any such alignment.

Under the hypotheses defining the marked class, `residualDifference_class` computes its image as the inverse marked class times the class of $z$. In particular this image is independent of the chosen alignment and representatives. By the kernel calculation of `MarkedResidual`, equality of the marked class and the class of $z$ is equivalent to the existence of one $t\in\ker f^*$ satisfying
$$ (i^*u(w))^{-1}i^*M.u(w)=t^{-1}w(t) $$
for every $w$. The continuity of the cocycle comes from the total cycles, without any continuity requirement on the full lifts.

For the absolute Weil group and a surjective **integral** map on cocharacters induced by $f$, `arithmeticTests_iff_geometric` gives a test at each transport of the marking. One needs a lift of the transport, an alignment, and a torus point $d$ representing $x s_U x^{-1}s_V^{-1}$ such that the restriction of $(r^*d)^{-1}$ to the fixed subtorus equals the source geometric character divided by the target character on matching cocharacters. Indeed `fixedRestriction_markedClass` computes the left side and `RatioTwist` computes the restriction of the ratio class. Injectivity of fixed restriction then recovers the whole comparison in `AbsoluteClass`. The residual cocycle calculation itself holds without surjectivity.
