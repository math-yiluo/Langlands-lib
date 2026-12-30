# The identity component of the fixed group

For the twist \(\theta\) of a quasi-split chart in characteristic zero,
`WeylRestriction.neutral` takes \(C\) to be the full twisted centralizer
at the identity and \(H=C^\circ\). The adjoint action at the identity is
just \(\theta\). Thus \(C\) represents its fixed subgroup. The preserved
geometric Borel pair witnesses quasi-semisimplicity, so `neutralReductive`
gives connected reductivity of \(H\). The composite inclusion \(j\) of
\(H\) in the ambient group is closed and satisfies \(\theta j=j\).

Two consequences of this construction are used in comparing chambers.

* A fixed cocharacter lifts first to \(C\) by representability, then
  to \(H\) because its source is a split torus. Fixed groups and
  formation of the identity component commute with the scalar extension
  in question, so the same argument applies over the algebraic closure.
* A vector fixed by the differential of \(\theta\) belongs to the Lie
  algebra of the fixed subgroup by the dual number description. The
  equality `lie_eq_range_identityComponent` expresses the vector as the
  image of a tangent vector in \(H\). In particular its underlying dual
  number point belongs to the range of the geometric inclusion.
