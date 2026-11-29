# Finite adelic Schwartz tensors with a prescribed integral family

`AdelicFiniteSchwartzTensorStatement` is a finite tensor construction on
actual affine group-scheme points over the finite adeles of a number field.
For a finite set of retained places and a family of local subgroups, it
assumes that the subgroup integral away from the retained places is clopen
and that the subgroup integral at every place is compact. It takes compact
open local levels at the retained places. The resulting adelic level is
compact open, and every finite Schwartz tensor of tests bi-invariant under
those levels is bi-invariant under that adelic level.

`finiteSchwartzTensor` evaluates the product at the retained local points
and multiplies by the indicator of the integral tail. For the support
bound, truncate each point to the retained places. The truncated parts
range in a compact product of the images of the local compact supports.
The complementary parts belong to the full integral subgroup. The same
bound applied to the local levels proves compactness of the adelic level.
Local constancy follows from the finite product and the clopen indicator.
Multiplication by a level element preserves tail membership and acts at
each retained place through its prescribed local level. This yields both
invariance identities, with one level for every tensor sharing those
local invariances.

The finite tensor evaluated at a full point uses its actual local
projections. At any retained place it factors as the local test times the
exterior with that factor removed. Inserting an arbitrary point at the
removed place fixes the exterior.
