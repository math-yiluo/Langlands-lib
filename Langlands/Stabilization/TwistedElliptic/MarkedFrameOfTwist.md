# Geometric marking from realization of a Weyl twist

`markedFrameOfTwist` proves `MarkedFrameOfTwistStatement`. Assume the
Weyl twist realization property and `EndoscopicPairStatement`. The proof
extracts `MarkedIndex.TorusData` for the given chart and applies
`markedFrameOfData` to the prescribed embedding. Write $S$
for the original endoscopic torus, $j$ for its marking in the endoscopic
group and $i$ for the prescribed maximal torus embedding.

1. `endoscopic_conjugate` applies maximal torus conjugacy over the algebraic
   closure. It gives $u$ from the prescribed torus to the coinvariant torus
   of $S$ and a point $y$ such that $\operatorname{Int}(y)i=ju$.
   `at_conjugate` expresses $i$ on points using $y^{-1}$.
2. `endoscopic_discrepancy` forms $r$ by the rule
   $r(\sigma(u(a)))=u(\sigma(a))$. Applying $\sigma$ to the point formula
   shows that conjugation by $y\sigma(y^{-1})$ induces $r$ on the original
   marking. `EndoscopicTorus.comparison` puts $r$ in the endoscopic Weyl
   group and then in the ambient one.
3. Apply `AdmissibleWeylTwistStatement` to get $x$ with these actions
   induced by $x^{-1}\sigma(x)$. `ambient_frame_of_data` gives a new torus and
   a frame whose quotient isomorphism $e$ is carried by $x^{-1}$.
   `comparison_iso` gives an isomorphism $f$ over the base field with
   $uf=e$ over the algebraic closure.
4. Now $\operatorname{Int}(y)if=je$. Applying `pairs_iff` and
   `at_conjugate` to this one square gives the pair comparison and
   the single conjugating element $y^{-1}$ required for the marking.

Only maximality of the prescribed elliptic torus is used in this step.
Its ellipticity enters the separate passage from a frame to a good index.
