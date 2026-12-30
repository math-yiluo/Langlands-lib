# Effective descent with the action on geometric points

`real_form` takes a connected reductive group $V$ over an algebraically
closed finite Galois extension $K/k$ and, for each Galois element, an isomorphism from the
corresponding pullback of $V$ to $V$. It assumes that the induced maps on
sections form an action. The construction follows the section comparison in
`Langlands.GroupScheme.Rational.RealCompactFormExistenceProof` and keeps track
of the action on the entire geometric group.

Pulling a section back twice and applying the comparison isomorphism gives
its pullback along the composite. Since the base maps are isomorphisms,
every geometric section of the double pullback arises this way. The action
law therefore gives the equality of the two composites on all sections.
Smoothness gives reducedness and density of rational points over this
algebraically closed field, so the equality holds on group schemes.

`SemilinearComponents.datumOfSemilinear` assembles these equalities into the
cocycle over the actual overlap. Finite Galois descent of affine group
schemes gives a model over $k$, and connected reductivity descends along the
field extension. Evaluating `Solution.semilinear` on the pullback of an
arbitrary section and using `rationalConjugate_eq_transport` identifies the
Galois action in the resulting chart with the prescribed one. The intended
application takes $k=\mathbb R$ and $K$ its algebraic closure.
