# A cuspidal test with nonzero orbital integrals on an elliptic open set

`Langlands.TraceFormula.exists_cuspidalEllipticTest` constructs a Schwartz–Bruhat function on
`GL_{r+1}(F)` for a nonarchimedean local field of characteristic zero. Its two-sided translates
have zero integral along every proper block unipotent radical. On a nonempty open set of regular
elliptic matrices, its orbital integrals are nonzero for every compatible choice of Haar and
quotient measures.

The proof chooses a uniformizer and a nontrivial additive character of the residue field. The
Kloosterman sum calculation in `Langlands.Representation.AffineGeneric.Kloosterman` gives a nonzero
residue class on which the sum is nonzero. Use `AffineGeneric.selectionTest` for this class, and
take the open fibre of `AffineGeneric.coordProd` in the pro-unipotent Iwahori. The vanishing
and orbital nonvanishing are `hasVanishingConstantTerms_selectionTest` and
`orbitalIntegral_selectionTest_ne_zero`. The nonzero coordinate product gives regular ellipticity
by `isRegularElliptic_of_coordProd_ne_zero`.

This is the ordinary auxiliary test used in a split factor of the global argument for
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, proof of Proposition 2.7, printed pp. 16–17. The construction here uses the
affine-generic test and its normalized Kloosterman average.
