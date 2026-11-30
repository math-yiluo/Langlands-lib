# Weak approximation and orbit isolation at finite places

The localization of an upper rational matrix extends its entries to the
completed tensor algebra over a lower finite place. The three-place selection
lemma applies `localTensorRationalDensity` to the product of the three prescribed
nonempty open sets.

At a split place, `localSplitGLHomeomorph` and `splitGLCoordinates` identify the
matrix group with a product of lower local matrix groups. Entrywise
application of the algebra splitting carries the Galois twist to cyclic
rotation. `localize_normAssociated` and `localSplitGLEquiv_normAssociated`
transport the rational associated norm. The ellipticity and orbit cutoff
lemmas apply `isSigmaElliptic_of_splitNorm` and `exists_splitEllipticOrbitCutoff`
to these localizations.

This is the weak approximation and split-place isolation step for the
elliptic density argument of Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1,
Proposition 2.7.
