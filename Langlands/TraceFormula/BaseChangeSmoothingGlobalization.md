# Globalization of the matched archimedean smoothing family

Choose a common finite set of base places. At these places choose finite local
Schwartz–Bruhat tests on the base and at the actual places of the upper field
above them. Use the integral indicators at the remaining finite places. Combine
these finite factors with a family of smooth matched archimedean tensors as in
`MatchedAdelicArchimedeanSmoothing`.

`BaseChangeSmoothingGlobalizationStatement` realizes each tensor at a successor
exponent as a single convolution on each of the base adelic group and the adelic
Weil group, for any ambient Haar measures. The two convolution factors are
pullbacks of smooth compact adelic tensors. The right convolution factor keeps
the prescribed finite tensor, so the right factors and the convolutions all
factorize over the common base level. The archimedean factor of the right kernel
uses the preceding exponent.

The proof applies `adelicTensorConvolutionNormalization` using the archimedean
Haar measures `νF` and `νE` of the family, which the structure
`MatchedAdelicArchimedeanSmoothing` identifies with the product Haar measures at
infinity, and the convolution identities of the family for those measures. It transports the convolutions by the base and Weil adelic
group isomorphisms. The factorization on the common base level is then the one
from `BaseChangeGlobalizationTensor`.
