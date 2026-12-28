# Geometric data for the change of base point

`RationalFactorReductionStatement` formulates an internal reduction
for the rational comparison in Labesse, *Stable twisted trace formula,
elliptic terms*, IV.2.1, p. 513. It uses `AdelicCoverChange` to separate
the calculation of the defects from the construction of the geometric
data. The precise factor conventions are those of `AdelicAbelianization`
and `ObstructionClass`.

Fix an alignment, a correction and the induced transport. Put
\(h=i(k)w\), with \(k\) the point in the alignment.
`RationalFactorGeometryStatement` asks for lifts \(E\) on the two
covers and a factorization \(O\) of the constant point \(h\), for each
pair of enlargements. They must have the following properties.

* `Base` asks for diagonal defects in the two equations at \(h\).
  The action `stableTwist` is Galois action followed by conjugation by
  the stable toral factor. `ambientTwist` uses the residual factor
  instead. On each cover apply the twist \(\Phi\) first and then
  conjugate the result by \(K\), the stable cover factor of \(O\)
  or its lift on the ambient cover. The required identity is
  \(E\circ\sigma\circ E^{-1}=\operatorname{Int}(K)\circ\Phi\).
  `toralTwist` evaluates the toral
  conjugation on the lift of the inner twisting cochain.
* `Commutators` asks for a toral extension of the correction on classes.
  For each translated toral input the corresponding action sends the
  stable cover factor \(K\) of \(O\) to \(Km\), with \(m\) on the
  stable cover torus. The class of \(m\) is the extended correction.
  For an ambient input the analogous equation uses the lift of \(K\)
  and the correction \(f'Z\cdot V\) evaluated on the input and its
  quotient.
* For each ordinary factorization \(C\) presenting an adelic coset the
  statement asks for a special factorization \(C'\) of a corresponding
  point. `Product` specifies its two cover factors by multiplication in
  the aligned coordinates, the three induced conjugation formulas and
  agreement on quotient classes.

The reduction asserts that this geometry implies
`RationalFactorTransferStatement`. Its motivation is the formula of
`AdelicCoverChange` for the two new defects. The diagonal factors
disappear on passing to classes and the commutator terms give exactly
the additional factors in `AdelicPair.Factors.Transfers`. This module
states the implication and the geometric input.
