# Matched finite test arrays at a split place

For a finite place `p` split in `L/K` with cyclic shift, `CyclicSplitFiniteCoordinates`
records the splitting of `K_p ⊗_K L` with its matching of labels to the places over `p`.
The normalized measures in these coordinates are the split product measures by
`splitPlaceNormalizedHaar`.

`CyclicSplitFiniteTest` gives the split factors and the upper tests on the actual
completions for a selected lower test `f`. The grouped tensor agrees with the split
tensor in the splitting coordinates. The compatibility with convolution, the
comparison of orbital integrals, and the transfer of the two support conditions
are `isSplitPlaceMatchedArray_of_splitMatchedTensor`. A test with vanishing constant
terms supplies an upper factor with vanishing constant terms at the first labelled
place. Elliptic support of the lower test gives twisted elliptic support of the
grouped tensor. Every lower test admits such an array by `splitMatchingUnitPadding`,
which places the test in the first factor and compact open convolution units in the
other factors.

`CyclicSplitFiniteAuxiliaryTestsStatement` gives both auxiliary choices for a
prescribed irreducible supercuspidal lower factor. The cusp-form test has lower
trace one and the regular elliptic test has nonzero lower trace. The proof uses
`splitSupercuspidalAuxiliaryTests` and the degree-one case of
`twistedSupercuspidalEllipticNonvanishing`. The procedure uses the tests of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter I, §6.3, printed pp. 54–57, in the Library's actual
completion coordinates.
