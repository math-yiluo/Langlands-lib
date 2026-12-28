# Identity components and algebraic inverse images

These lemmas supply the component requirement of `Barred` in the matrix
formulation of Arthur's central quotient comparison in §8 of *Unipotent
Automorphic Representations: Global Motivation*.

For a regular surjection between algebraic complex matrix groups,
`QuotientComponents.image` identifies the image of the identity component
with the identity component of the target. The source identity component
is closed and has finite index by `FiniteComponents.finite`, so it is open.
The open mapping theorem used in `FiniteComponentLift.open_map` shows that
its image is an open subgroup. This image is also closed and contains the
identity, hence contains the target identity component. Continuity gives the
opposite inclusion. The hypothesis `CentralQuotient` supplies the surjection
and regularity throughout.

`preimage` regards the inverse image of a matrix subgroup as an ambient
matrix subgroup. For an algebraic subgroup, first impose the equations of
the source group. Then substitute the regular entries of the homomorphism
into the target equations. `LaurentImage.algebraic_of_equations` deals
with the inverse coordinates. Restriction to the preimage of a subgroup
of the target preserves surjectivity, centrality of the kernel and regularity.
