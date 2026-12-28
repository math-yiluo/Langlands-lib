# Independence of the Weyl number

`WeylIndependence.independent` proves that two `WeylFibre` enumerations
over the same union of components give the same cardinality and the same
`iWeight`, assuming `TorusConjugacy`. The comparison concerns the
numerator and Weyl cardinalities of Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, (8.1), p. 54. It allows both
the charts and the positive systems to change.

Conjugation carries the tangent space to itself. Indeed, precomposing
a polynomial vanishing on the neutral group with conjugation gives
another such polynomial. The first-order path calculation in
`MatrixTangent` evaluates its derivative on $V$ as the derivative of the
original polynomial on $bVb^{-1}$. Transporting a nonzero weight vector
this way identifies the roots via the integral character equivalence
of `WeylCoordinates`. In particular the action of each normalizer
representative is a `RootMap`. Intertwining gives equality of the
signs by `RootOrientations` and of the determinants by `det_equal`.

Conjugacy of the two maximal tori supplies $b$ in the neutral group.
Conjugation by $b$ preserves the union. Matching each conjugated
representative to its target coset gives an injection by uniqueness
of the original coset representatives. The inverse conjugation gives
an injection the other way. Finiteness makes the matching bijective,
and reindexing the full filtered Weyl sum completes the comparison.
