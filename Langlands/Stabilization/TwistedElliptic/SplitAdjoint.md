# Torus duality at a fixed splitting field

Let \(K/F\) be a finite Galois subextension of an algebraic closure of a
number field \(F\). For each torus \(T\) split by \(K\),
`HasseCharacters.Splitting.pairing` identifies its Hasse kernel with
the characters of `Singular.DualCentreSha` and takes the trivial class
to the trivial character. `Splitting.adjoint` proves that these pairings
intertwine the two induced maps for **every** \(F\)-morphism between
tori split by \(K\). In particular the pairing used for a torus depends
only on the torus and the level in this construction.

The argument adapts `Elliptic.TorusShaDualityProof` to keep one set of
coordinates on each torus, whether it occurs as source or target.
`toFundamental` extends a cocharacter over \(K\) to the algebraic closure
and applies `torusLatticeEquiv`. Its compatibility with Galois action
shows that the action on the fundamental group factors through
\(\operatorname{Gal}(K/F)\). Its compatibility with torus maps follows
from `latticeEquiv_latticeMap` and `torusLatticeEquiv_natural`.

Use these coordinates in `charEquiv`. The Galois description takes
zero in the finite-level cokernel to the neutral class, and a character
evaluates to one on zero. For adjunction, represent the source Hasse
class by a cokernel element. `galoisKernelEquiv_natural` identifies its
pushforward. On the other side, `kerOneEquiv_natural` identifies
pullback on the finite-level localization kernel with the actual map
on `DualCentreSha`. The naturality of `cokernelHomologyEquiv` and of
`shaCharEquiv` then gives the desired evaluation equality.

The argument compares tori at the same level. It does not establish
independence of the splitting field.
