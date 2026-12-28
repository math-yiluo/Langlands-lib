# The connected comparison and the remaining components

`SigmaConnected.compare` implements the connected part of Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8,
pp. 55–57, in the proof of Theorem 8.1, (8.2). The family is
`SigmaRecursion.value` for a choice of enumerations. In the finite-centre
case its defining comparison for those choices extends to arbitrary
enumerations by `WeylIndependence` and `EllipticIndependence`. The latter
uses `SigmaReductions.quotient`, so this step still assumes
`FiniteCenterInput`. In the infinite-centre case `InfiniteCenter.vanish`
gives zero on both sides.

`SigmaConnected.reduce` combines this step with `SigmaReductions.reduce`.
Connected groups contribute their full group as the unique component.
For each component of a disconnected group with non-toral identity
component it now suffices to establish the comparison for **one**
Weyl enumeration and **one** elliptic transversal. The two independence
lemmas give the comparison for all enumerations of that component.

The hypotheses left in this reduction are conjugacy of maximal tori,
the enumeration input of `SigmaReductions`, the torus comparison of
`TorusComparison`, central quotient realizations, the equalities of
Weyl numbers and proper-centralizer sums for finite-centre quotients,
and the indicated comparisons for disconnected groups. In particular
this is a conditional reduction of `SigmaStatement`.
