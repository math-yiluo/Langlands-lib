# Passing Weyl representatives to the derived cover

`weylLiftOfFixed` proves `WeylLiftOfFixedStatement`. Given the subgroup
$H$ from `FixedWeylStatement`, take the simply connected cover of its
derived group. The derived group is quasi-split by
`TorusTransfer.isQuasiSplit_derived`, and quasi-splitness lifts through
the central isogeny. The composite into the ambient group is defined
over the ground field and fixed by the twist. The maximal torus preimage
property follows from `derivedCoverMaximalTorusComap` evaluated on
geometric points.

Write a representative in $H$ as a central element times a point of the
derived group. The central element belongs to the maximal torus of $H$
by the maximal torus centralizer theorem. Its image therefore belongs
to the ambient torus. Left multiplication by the inverse of this image
preserves `Carries` by `Carries.incl_mul`. The remaining factor lifts
through the finite surjective covering morphism over the algebraic closure.
