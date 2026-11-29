# Ordered smooth convolution matching at an infinite base place

`SplitInfiniteConvolutionMatchingStatement` takes compact smooth functions on the actual upper completions over an infinite place of a cyclic extension unramified at infinity. If the cyclic degree is at least two, their pure tensor is concordant with a single convolution of two compact smooth lower tests for a suitable upper Haar measure and the prescribed lower Haar measure.

The completed tensor algebra has cyclic shift coordinates over the base completion. Comparing these coordinates with the actual completion factors gives a reindexing, because each algebra homomorphism from a finite product of the base field to that field evaluates a single coordinate. The unramified identifications of the completions transport the upper factors to the base group. This transport is smooth in the real or complex matrix charts.

`splitContinuousMatching` matches the ordered convolution of the reindexed factors with the upper tensor in split coordinates. The Haar measure and concordance transport back to the actual tensor algebra by the ring equivalence. The ordered convolution is smooth by induction using `gardingKernelConvolution` in the charts. Splitting off the first factor writes it as one convolution of smooth compact tests.
