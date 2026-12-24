# Label sums for one ordinary summand

`DiscreteComponent.termLabels` sums the trace of one unweighted index
over the full family's Hecke labels of radius \(t\). This uses occurrence
in a summand to specify the actual labels. A coefficient of a class can
cancel in the full distribution even when the class contributes to the
individual index.

For a term with finite profiles, use the family consisting of this one
term with weight one. The translate estimate on the radius selection
restricts to each label and passes to central translates. This proves
`translated_term_traceClass`. Disjointness of the label selections and
the trace expansion for the singleton family give `translated_term_hasSum`,
so the series converges absolutely at each central translate.

Suppose the projected lift is left invariant outside the chosen places,
the outside level matches the adelic levels, and the outside spherical
algebras satisfy `SphericalOff`. For a class on the support of this
term with nonzero character value, the outside fixed space is nonzero.
The commutative outside Hecke algebra gives a label. Since the individual
coefficient is nonzero, the class occurs in this term and therefore
witnesses membership of that label in the family's set. Disjointness
gives uniqueness in `term_label_of_invariant`.

This coverage is needed only after projecting to the central character.
Applying `TraceFamily.average_slices` to the singleton family proves
`termLabels_average`, including integrability of the character-weighted
sum and equality of its central average with `projectTerm`.
