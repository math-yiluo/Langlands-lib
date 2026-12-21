# Compact profiles for a unitary representation of finite length

`finiteLength_profile_bound` gives a linear bound in the dimension of the
profile space for an admissible unitary representation of a real reductive
group of inner type whose Harish-Chandra module has a specified infinitesimal
character. The constant is independent of the profile space.

Admissibility passes to the Harish-Chandra module. The Library's finite length
theorem at a specified infinitesimal character gives the descending chain
condition on stable subspaces. The unitary decomposition theorem then supplies
finitely many closed irreducible invariant summands spanning the Hilbert space.

For each summand, the multiplicity theorem for a self-adjoint polar matrix
realization bounds the multiplicity of any irreducible compact type by its
dimension. `intertwiners_bound_of_irreducible` extends this to every continuous
matrix representation. Orthogonal projections onto the summands commute with
the representation, so they map each intertwiner to a family of intertwiners
into the summands. Their joint kernel is zero because the summands span.
Adding the bounds gives `finite_sum_intertwiner_bound`. Applying
`finrank_le_of_profiles` now gives the result, with the number of summands as
constant, including zero for the zero representation.
