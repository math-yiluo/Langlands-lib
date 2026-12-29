# Realizing a twisted cocharacter action

`WeylLift.exists_twist` takes a geometric automorphism $d_\sigma$ of a torus
$C$ for each Galois element, satisfying the cocycle equation and equal to the
identity on an open subgroup. It produces a torus $T$ and a geometric
isomorphism $f:T\to C$ satisfying
$d_\sigma(\sigma f(t))=f(\sigma t)$ on geometric points.

The construction follows the cocharacter argument of
`Elliptic.StronglyRegularStableClassRationalProof`, using the convention
that $d_\sigma$ carries the conjugate point back to the original one.
The twisted action sends $x$ to $d_\sigma\circ\sigma(x)$. Its kernel
contains the intersection of the given open subgroup with one acting
trivially on the ordinary lattice, supplied by `torusLatticeGaloisContinuity`.
The related lemma `open_equivariant` uses such subgroups for two tori to
show that a geometric isomorphism intertwines the action of an open subgroup.

Apply `torusGaloisCocharacterRealization` to the twisted lattice. As in
`Elliptic.DualRealization.WeylTransport`, an isomorphism of the split
cocharacter lattices gives inverse morphisms of split tori. This step is
written for an arbitrary universe. Testing on cocharacters identifies
$d_\sigma\circ\sigma(f)$ with $f$, and `FixedTate.conjugate_at` gives
the point formula.
