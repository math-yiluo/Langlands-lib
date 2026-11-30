# Split finite-place tests on the upper completions

At a split finite place, the prescribed cyclic coordinates and the product of
actual upper completions both describe the completed tensor algebra. A field
coordinate of their comparison sends exactly one coordinate idempotent to one.
Multiplying by that idempotent identifies the component map with evaluation
followed by scalar extension. Surjectivity and injectivity of the tensor
comparison then give a bijection between the upper places and the cyclic
indices.

`exists_splitUpperMatrixCoordinates` combines this bijection with the degree-one
completion equivalences and applies the coefficient identity entrywise to
invertible matrices. `exists_splitUpperPlaceTests` pulls each Schwartz–Bruhat
factor back along the inverse of its local matrix equivalence. The component
identity `finiteComponent_cyclicWeilAdelicMap` and reindexing the finite product
identify the resulting product of upper tests with the ordered tensor of tests
on the lower local Weil group. A cuspidal factor remains cuspidal under this
pullback by `hasVanishingConstantTerms_comp_ringEquiv`. Every value of the
upper test at the place \(w\) is a value of the factor indexed by \(a(w)\),
since the upper test is that factor composed with a map. This is the comparison
used when choosing the split auxiliary place in the proof of Arthur–Clozel,
Chapter 1, Proposition 2.7.
