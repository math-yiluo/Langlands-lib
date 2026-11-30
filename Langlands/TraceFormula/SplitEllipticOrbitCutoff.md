# Compact open cutoffs for twisted rational classes at split places

At a split finite place the twisted class determines the ordinary conjugacy
class of the ordered product of the local matrix coordinates. The open regular
elliptic locus for this product is nonempty by `SplitEllipticAuxiliary` and
the product chart in `SplitMatchingConvolution`.

`isSigmaElliptic_of_splitNorm` uses `splitAssociatedNorm_coordinate` to identify
the characteristic polynomial of the ordered product with the localization of
the rational associated norm polynomial. Separability and irreducibility of
the localized polynomial descend along the coefficient map. This is the
ellipticity criterion for the rational twisted class.

`exists_splitEllipticOrbitCutoff` applies `rationalRegularOrbitCutoff` to the
associated rational norms of the finite list. Conjugating the ordered product by
the associated conjugator at the chosen tuple puts it in this ordinary cutoff.
Continuity of the ordered product permits compact open coordinate
neighborhoods whose product lies inside its preimage and the prescribed open
set. A twisted translate of a competing localization in this box makes the
localized associated norm conjugate into the ordinary cutoff. The rational
twisted conjugacy assertion then follows from the cutoff theorem.

This uses the associated norm and rational conjugacy conventions of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1, §1, especially Lemma 1.1. The use of auxiliary
finite places in the density argument is in the proof of Chapter 1,
Proposition 2.7.
