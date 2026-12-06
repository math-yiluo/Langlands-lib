# Presentations of factored general linear cuspidal summands

`GeneralLinearFactoredCuspidalPresentationsStatement` associates a cuspidal
operator realization and a spectral presentation to each irreducible closed
summand of the cuspidal Hilbert space for a positive central quotient of
\(\mathrm{GL}_{r+1}\). The presentation carriers can lie in a universe
independent of the number field. The form-class map of the realization has
dense image in the given summand. Its presented finite local components are
irreducible and admissible. In the local scheme coordinates, they are
equivalent to the components of the supplied restricted trace factors.

The proof uses `generalLinearCuspidalSummandRealization` and the existence of
an irreducible admissible finite slice. `CuspidalSpectralPresentation.exists_small`
gives the presentation at the specified universe. If two realizations have
the same isomorphism class, cuspidal operator multiplicity one gives equality
of their realization spaces. Their form-class maps then have equal ranges,
and the closures identify the two summands. The local equivalence uses
`presentedLocalComponentEquivOfHilbertOccurrence` on the occurrence supplied
by each restricted trace factor.
