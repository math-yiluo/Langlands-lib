# Exactness of tangent maps for a central refinement

The ambient central sequence has surjective differential over every coefficient
algebra. The quotient is smooth because its kernel is a smooth torus, so the
lifting result for dual numbers applies. On the other side of the sequence,
`lie_exact_algebra` identifies the differential kernel with the range of the torus
differential by evaluating the equality of kernel functors on dual numbers.
Centrality on the same test object shows that adjoint actions fix these
vectors pointwise.

For a refinement, the representative of the projected coset specializes to
the projection of the specialized representative. Apply `mem_modelLie_untwist`
to the two descended models, with coefficients extended to the tensor product
of the local field and the algebraic closure of the ground field. The given
preimage equality of subgroup functors applies to the resulting infinitesimal
points. Since the projection differential commutes with coefficient change and
intertwines the adjoint actions, this proves `modelLie_preimage` over the local
field itself.
