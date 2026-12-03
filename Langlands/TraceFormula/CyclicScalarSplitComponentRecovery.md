# Recovery of a local component at a split place

Let `L/K` be a finite extension of number fields with a `K`-algebra
automorphism `σ` and compact additive adele quotient `𝔸_L/L`. Fix scalar
cuspidal spectra with their factored spectra, matched archimedean convolutions,
normalized finite Haar data, and a finite level. A σ-stable upper realization
has a spectral presentation and a form-class map with range in a fixed upper
summand. One nonzero scalar relates the weight of that summand to the chosen
lower weight for every norm-supported matched array at this level.

Take a cyclically split place `p` of the level. The components above it and
the specified lower realization `Λ` at `p` are irreducible and admissible.
On every local test, the lower summand's distribution transported to the
matrix group agrees with the ordinary trace of `Λ` for the normalized measure.
The reference array has norm-supported lower tests and nonzero lower weight.
Its upper cusp-form place lies above its lower cusp-form place, which differs
from `p`. If `p` is the elliptic place of the array, assume `Λ` is supercuspidal.

`CyclicScalarSplitComponentRecoveryStatement` identifies each presented
component above `p`, pulled back through the completed embedding, with `Λ`.

The proof fixes the local pairs of the reference array away from the split
place. At the split place the new lower test can be arbitrary, with
regular elliptic support required when maintaining the elliptic condition.
`cyclicScalarWeightsAtPlace` factors out the coefficients away from this
place. Nonvanishing of the reference weight ensures both coefficients are
nonzero. `cyclicScalarSplitPresentationTrace` identifies the remaining upper
factor with a nonzero multiple of the character of the actual pulled-back
component. The supplied lower trace equality identifies the lower factor. Hence
these ordinary characters are proportional on the indicated tests.

On unrestricted tests, proportional character separation gives the desired
equivalence. On elliptic tests, `ellipticTraceRigidity` identifies the upper
pullback with a determinant twist of the lower supercuspidal component.
Here the determinant group is the whole unit group, so the twisting
character is trivial.

This is the split-place identification in the trace comparison argument of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter I, §6.3, printed pp. 56–57.
