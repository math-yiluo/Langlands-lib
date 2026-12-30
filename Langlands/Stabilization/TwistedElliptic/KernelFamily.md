# A common level for a finite family of cycles

For a degree-zero cycle of the complex of adelic classes, `Model` consists
of a two-cochain and a one-cochain on a finite Galois group, with values
in the tensors of idèle classes with the cocharacter lattices of $A$ and
$B$. Their evaluations after inflation must be exactly the first two
components of the given cycle. No choice of representative for the last
component enters this construction.

The proof of `eventually_model` imposes four lower bounds on the finite
Galois field. Local constancy makes each cochain invariant under right
translation by a suitable fixing subgroup in each argument. These give
the first two bounds. Compactness gives finite range for both cochains.
By `exists_levelClass_finset`, all values of each cochain have adelic
representatives at some finite level. These two more bounds ensure the
same at any larger level by extension of scalars. At a splitting level,
`levelClass_mem_range_tensorValue` now gives tensor representatives.
A section of restriction of automorphisms defines the finite cochains,
and right invariance proves the required evaluation identities.

In `Model.cocycle` and `Model.middle`, lift the finite automorphisms and
apply injectivity of tensor evaluation. Equivariance and compatibility
with the first arrow turn the required equations into the first two cycle
equations. Consequently `Model.exists_form` applies the finite group
calculation of `KernelTensor` for any cocycle representing a Tate class.
Finally `common_level` takes the compositum of the bounds for all cycles
in a finite family with splitting fields for $A$ and $B$.
