# Selection in the ordinary general linear cuspidal Hilbert sum

`GeneralLinearCuspidalSummandSelectionStatement` puts a cuspidal realization
trivial on the positive split centre in an irreducible closed summand of a
supplied ordinary cuspidal Hilbert sum. Its forms descend to the positive
central quotient by `generalLinearCuspidalForm_descends_of_splitCentre`. The
resulting form-class map is dense in an irreducible cuspidal subspace by
`generalLinearCuspidalRealizationSummand`. Unitary Schur gives an equivariant
isometry to a summand of the Hilbert sum, and cuspidal multiplicity one
identifies the subspaces.

`isTrivialOnSplitCentre_arithmeticComap` preserves the centre condition under
arithmetic pullback by a field automorphism. The automorphism fixes the
positive real ideles since its action fixes rational scalars, acts continuously
at infinity and preserves the finite identity. The pullback evaluation formula
then gives the same invariance for the transported forms.
