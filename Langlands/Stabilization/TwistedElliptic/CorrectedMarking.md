# Marking a rational elliptic point before choosing a character

For a connected reductive group over a number field and a twisted inner form
with quasi-split chart `L`, take any rational elliptic point `p`, including a
singular one. `CorrectedMarkingStatement` asks for a resolution `R` of its
stable centralizer with anisotropic `R.Ssc` and `HasFixedData` for the twisted
adjoint action at `p`. Thus a Borel pair over the algebraic closure is preserved,
the fixed subgroup in the ambient torus is identified, and tori in its inverse
image in the covering torus are anisotropic.

The same `R` must admit a `Corrected.Marking` in some elliptic endoscopic
torus `T` of `L`. A single transporter realizes an ordinary prenorm, places its
cochain in the torus, and gives the required geometric formula for the ambient
embedding. The point represents a rational target class. The isomorphisms from
the endoscopic torus, its cover and its quotient to their rational counterparts
are defined over the number field and commute with the two structure maps.

This is an internal strengthening of the character-independent existence clause
of `Corrected.Indexing.realize` in `CorrectedEllipticStabilization`. It retains
the adaptation data of `EllipticResolutionStatement` for later comparisons.
The motivation is the passage from rational points to prenorms in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), III.3.1–6, pp. 500–502.
There is no specialness requirement and no assertion here about extending a
character or linking classes.
