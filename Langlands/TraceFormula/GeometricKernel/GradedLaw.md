# Haar transport for multiplication in graded coordinates

`GradedLaw` is a binary operation on coordinate vectors over all
commutative algebras over a field. It is natural and commutes with
weighted dilation by two. The group axioms enter through an identification
of the operation over the adeles with a group law.

`GradedLaw.measurePreserving` is an internal transport result for
unipotent integration. Let $k$ be a number field, let the weights be
positive, and give a locally compact group $H$ a homeomorphism $\Phi$
onto a finite power of $\mathbb A_k$ carrying multiplication to the
specified operation. Suppose a self-map of $H$ is represented in
these coordinates by a `DilationMap` surjective on $k$-vectors.
Then the map preserves any Haar measure of $H$.

The proof extracts the triangularity of left translations from the
binary operation. The map `shear` sends $(a,x)$ to $(a,ax)$ in the
two copies of the coordinate space with repeated weights. By
`GradedDilation` it is given by graded polynomials. If $x$ and $y$ agree
below degree $d_i$, then $(ax)_i-(ay)_i$ is computed by applying the
linear part to $(0,x-y)$. This is independent of $a$. Taking $a$ to be
the left identity gives $x_i-y_i$. Thus the change in coordinate $i$
under left translation depends only on lower degrees (`translate_congr`).

The finite triangular translation theorem now gives invariance of the
product measure under all left translations in the chart. Its transport
to the group is Haar by this invariance and the homeomorphism property.
`GradedPolynomial.measurePreserving_apply` gives preservation of the
coordinate measure for the indicated self-map. Conjugating the map by
$\Phi$ and using uniqueness up to scale concludes the proof.
