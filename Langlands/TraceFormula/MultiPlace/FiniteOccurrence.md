# The Hilbert model of a finite-place occurrence

The Hilbert carrier is the closure of the image of the algebraic intertwiner.
Any closed invariant subspace of this closure has an orthogonal
projection commuting with the local action. Its composite with the occurrence has
smooth values in the closure. Admissibility and the compact-open fixed-vector
comparison in `IsotypicTrace.OccurrenceClosure` lift this composite to the original
irreducible. Algebraic Schur gives a scalar. The kernel is all of the closure when
the scalar vanishes, and the image contains the dense occurrence otherwise. This
gives the Hilbert irreducibility direction of Getz–Hahn, Proposition 5.3.8,
printed p. 141 (PDF p. 156), for an occurrence with admissible source.

For a Schwartz–Bruhat function, a compact open subgroup of bi-invariance puts the
image of the integrated Hilbert operator into the corresponding fixed vectors.
Those vectors are images of the finite-dimensional algebraic fixed vectors. The
trace ideal shows that the integrated operator, which factors through this finite
space, is trace class. Equivariance identifies the integral on the algebraic
occurrence with the algebraic Hecke operator. The finite-range trace formula gives
the distribution character of `Langlands.Character.distribution`.
