# From an algebraic Levi decomposition to a topological chart

`ArchLevi.exists_chart` proves the realization part of `ArchFactorsStatement`.
The construction uses the topology on rational points from
`PointTopology.RepresentedSubgroup`, the inverse multiplication coordinates
of `GroupScheme.Rational.LeviRetraction` and the adjoint calculation of
`SimultaneousTransfer.RadicalChart`.

A closed immersion gives a closed embedding on rational points. In particular
the rational points of the radical are homeomorphic as a group to the image
subgroup. The multiplication isomorphism identifies the product of the Levi
and radical points with the parabolic points. Both components of the inverse
are continuous because they are induced by scheme morphisms. Composing with
the parabolic inclusion gives the closed embedding required in the ordinary
Iwasawa chart.

`ArchLevi.ad_rad` uses the radical square to identify the action on points with
conjugation by the twisted element $j(y)$. This proves stability in both
directions, and comparing with the action at $y=1$ proves normalization by
Levi points. The twist equation gives compatibility with the right action, since
$i(\beta(m))=z\alpha(i(m))z^{-1}$ implies $j(y\beta(m))=j(y)\alpha(i(m))$.
For the twisted product embedding, change the radical coordinate by the action
at $1$, apply ordinary multiplication, then translate on the right by the
chosen origin $z$. The specified compact subgroup and factorization supply
the remaining Iwasawa data.
