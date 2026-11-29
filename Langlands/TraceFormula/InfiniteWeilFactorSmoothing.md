# Convolution in the actual infinite factors of Weil restriction

`infiniteWeilMatrixCoordinates` is the matrix-unit homeomorphism induced by the
actual decomposition of the completed tensor algebra. Its projections are the
entrywise maps to the upper completions.

`InfiniteWeilFactorSmoothingStatement` chooses Haar measures at the upper
completions for any given Haar measure on the completed Weil group at the base
place. It expresses every positive convolution power of a compactly supported
continuous tensor as the tensor of the local powers for these same measures.

In matrix coordinates the transported Haar measure is a positive scalar times
product Haar. Put this scalar on one upper factor, which exists since every base
place has an upper place. The rectangle formula identifies the resulting product
with the transported Haar measure. Convolution powers then factor by
`finiteProductSmoothingPowers`.
