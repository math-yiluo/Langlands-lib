# Ultraproducts of valued fields with inertia

`OrbitInertia.valuedFields` supplies the valued field used in the compactness
argument of `TwistedOrbitCompact`. For an ultrafilter $\mathcal U$ on the
index set, call a condition *eventual* if the indices satisfying it belong to
$\mathcal U$. The input consists of algebraically closed fields $E_i$,
valuation subrings $V_i$ and ring endomorphisms $t_i$ satisfying `Inertial`.
This predicate means that for every $x\in V_i$, the difference $t_i(x)-x$
belongs to the maximal ideal of $V_i$.

The proof constructs the quotient of $\prod_i E_i$ by the ideal of eventually
zero families. Any element outside this ideal is eventually nonzero, so the
family of its pointwise inverses gives an inverse modulo the ideal. This proves
maximality. To prove algebraic closedness, lift an irreducible polynomial over
the quotient to a polynomial over the product. The coefficient at the positive
degree of the original polynomial is eventually nonzero. At these indices the
specialized polynomial has a root. Choosing such roots and using zero elsewhere
produces a root in the quotient.

Membership in the new valuation ring is eventual membership in $V_i$. This is
well defined on the quotient, and the valuation alternative follows from the
ultrafilter alternative applied to the family and its inverse. The $t_i$ induce
a ring endomorphism of the quotient since they preserve zero. On integral
elements its difference from the identity is eventually integral and a nonunit.
If the resulting difference had an integral inverse, representative families
would give an inverse in some $V_i$ where the difference is a nonunit. This
proves `Inertial` in the quotient. All these transfer properties are proved
directly for the indicated rings and maps.
