# Isolation of a rational twisted class at a split place

Localization commutes with the twist because it commutes with applying a
group scheme automorphism to an adelic point. Every principal norm-one
point is the diagonal image of a rational Weil point, whose rational
matrix is read by `rationalWeilGLEquiv`.

`exists_isolatingSplitWeilOrbitTest` starts with a compact set in the
norm-one group on which the split ordered products are regular elliptic.
The rational classes meeting this set are rationally σ-elliptic by
`isSigmaElliptic_of_splitWeil_twistedConj`. Apply
`exists_twistedClass_representatives_of_sigmaElliptic` and read the
rational matrix of each representative. A split cutoff for this finite
list is supplied by `exists_splitWeilOrbitTest`; it and its upper-place
factors take only the values zero and one. A rational orbit meeting
the compact set and detected by the cutoff has the same rational twisted
class as the given matrix, since localizing a rational twisted
conjugation retains the twisted conjugation equation.

This is the split-place isolation step in the density argument of
Arthur–Clozel (1989), Chapter 1, Proposition 2.7, printed pp. 15–16.
