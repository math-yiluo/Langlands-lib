# Prescribing torsion values

To adjust root vectors by torus translation one needs simultaneous control of independent characters. The torsion subgroup of the complex units is divisible, since a nonzero integral root of a torsion unit is again torsion. Baer's extension property therefore extends a choice of torsion values from a linearly independent family to a homomorphism on the character lattice. `TorusLattice.evaluate_surjective` realizes it by a torus point, whose finitely many coordinates all have finite order.

A finite-order element normalizing a torus remains of finite order after multiplication by such a point. Expanding a power writes the extra factor as a product of conjugate torsion elements of the abelian torus. At an exponent killing the original element this leaves a torsion element.
