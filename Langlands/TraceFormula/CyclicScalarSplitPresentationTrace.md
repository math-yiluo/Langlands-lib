# The trace of a fixed upper summand on split matched arrays

Let `L/K` be a finite extension of number fields with a `K`-algebra
automorphism `σ` and compact additive adele quotient `𝔸_L/L`. Fix scalar
cuspidal spectra with their factored spectra and a twist-fixed Weil summand.
Take a σ-stable cuspidal realization over `L` with a spectral presentation
and a linear form-class map into the Weil cuspidal `L²` space whose range
lies in the fixed summand. At a finite place `p` with cyclic shift split
coordinates, assume every presented component above `p` is irreducible and
admissible, and choose a place `q` above `p`.

`CyclicScalarSplitPresentationTraceStatement` gives irreducibility and
admissibility of the component at `q` pulled back through the completed
inclusion. One nonzero scalar relates the summand's local twisted trace to
the ordinary trace of the lower test against the pullback. This scalar is
chosen before the lower test and its `CyclicSplitFiniteTest` array, for the
normalized finite Haar measures.

The completed inclusion in split coordinates is a continuous field
isomorphism, so it preserves admissibility and irreducibility. The theorem
`cyclicScalarUpperGroupedPresentationFactor` identifies the summand's local
twisted distribution with a twisted distribution of the grouped presented
components. Then `splitPlaceUpperTrace` and `splitTensorTwistedTrace` evaluate
that distribution on the matched array, with the normalized Haar relation
from `CyclicSplitFiniteCoordinates.isSplitProductHaar`. The scalar depends on
the intertwiner and the chosen component and is independent of the array.

This is the split-place trace comparison in Arthur–Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter I,
§6.3, printed pp. 56–57, expressed using the local factors of the Weil summand
and actual completion coordinates.
