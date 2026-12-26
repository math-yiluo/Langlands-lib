# Computing the quotient in determinant coordinates

`componentSigns` proves `ComponentSignsStatement` using the kernel of the
composite `d.read` from the unbarred centralizer to the multiplicative form
of the quotient `(signPresentation D).S` of the bit space.

The kernel of the projection on bit vectors consists of the admissible
vectors of the form $cz$ (the field `zero` of `signPresentation D`). Over
$\mathbb F_2$, the coefficient $c$ is either zero or one. Lift the zero
vector by the identity. If the vector is $z$, its admissibility gives a
fixed central lift with matrix $-1$ by `exists_neg`, and `neg` computes its
image. Conversely, `fixed` and `neg` put the images of all fixed central
elements in the kernel. Hence this kernel equals the image of the fixed
centre under `d.det`.

Pulling it back along `d.det` gives the join of the fixed centre and the
kernel of `d.det` by `Subgroup.comap_map_eq`. The latter kernel is the
identity component by the field `kernel`, so the kernel of `d.read` is
`componentKernel` (`read_kernel`). Since `d.det` and the projection are both
surjective, so is `d.read` (`read_surjective`). Transport along the kernel
equality and the first isomorphism theorem give `equiv`, an identification of
`ψ.Components` with the sign quotient, and `equiv_proj` records by `rfl` that
it sends the class of each representative `g` to `d.read g`.

For the unitary comparison, compose that equivalence with the equivalence
supplied by `MokSignsStatement` for `signPresentation D`. The first part of
`Signs.ReadsMok` gives multiplicativity, so the composite is a multiplicative
equivalence, and the second part gives the formula for each representative.
In the regular case, `Signs.InSum` provides some lift with all bits one at the
multiplicity-two indices. Subtract that lift from the given one. The
difference projects to zero, so at coordinate $i$ it equals $cz_i$. This
vanishes whenever the multiplicity is two, since then $z_i$ is the reduction
of two, which is zero in the bit field. Thus the given lift also has all
those bits equal to one. Conversely, the given lift itself then witnesses
`Signs.InSum`. Combined with the characterization of `ell1 q r` in
`MokSignsStatement`, this gives the final assertion on every representative.
