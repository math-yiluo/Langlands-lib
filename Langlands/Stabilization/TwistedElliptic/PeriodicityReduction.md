# Periodicity from the index of the class edge

`Enlargement.Volume.periodic_of_invariance` combines the translation
lemmas for a special point with `Inner.Measures`. Use `specialSpaceStatement`
to obtain the descended endpoint and class. Given a neighbourhood on which
finite twisted conjugation preserves the test, `Model.small_lift` matches
each sufficiently small enlarged torus point trivial at infinity with an
element of that neighbourhood. `Model.endpoint_translate` identifies the
new endpoint with the twisted conjugate in the normal enlargement, so
`Periodicity.value_conj` preserves the sign as well.

`Inner.classOf_translate` computes the class shift using the inner and
enlarged conjugation laws and `transporterClassStatement`. It is the product
of the prescribed edge class and an ambient class independent of the
integration variable. The change of variables in `PeriodicityMeasure`
places the edge class in the join of the ambient image and `periods`.
`finiteIndex_of_finite_shifts` gives finite index of this join from the index
of the class edge. This proves the covariance for every character.

For a Tamagawa volume, choose an inner form realizing the measures and
construct its descended model. `test_invariance` supplies the neighbourhood
for the test and `fixedAverage_invariance` gives the same neighbourhood for
each central average. Applying the argument to both yields
`periodic_of_classEdge` for every supplied averaging measure.
