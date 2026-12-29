# Lifting Weyl elements individually

`WeylLiftStatement` is a geometric input for constructing the regular class
of `RegularWeylTwistStatement`. For each endoscopic torus $S$ satisfying
`Geometric`, it asks for a simply connected quasi-split group $D$ and a
Galois-equivariant homomorphism $p$ from its geometric points into those of
the ambient group, with image fixed by the twisting automorphism.

The inverse image under $p$ of the full torus of $S$ on geometric points
must be the geometric points of a maximal torus $C$ of $D$ over the base
field. For each ambient Weyl element $r$ of $S$ some point of $D$ must
have image carrying $S$ to itself with action $r$ on the quotient torus.

`RegularWeylOfLiftStatement` asserts that these conditions suffice for
`RegularWeylTwistStatement`. The formulation comes from lifting Weyl actions
to the simply connected cover of a derived group. The inverse image condition
allows one to pass from the individual lifts to a cocycle of automorphisms of
$C$. This separates the group geometry from the subsequent choice of a
strongly regular point.
