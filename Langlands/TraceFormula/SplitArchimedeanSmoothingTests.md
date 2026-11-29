# Smooth matched convolution powers at an unramified infinite place

Suppose a number field extension is cyclic and unramified at its infinite places.
Take a compact smooth test on the base completion. On each upper completion,
pull it back by the inverse of the canonical map from the base completion. Set
the initial lower test to the ordered convolution of one copy of the base test
for each place above it.

`SplitArchimedeanSmoothingTestsStatement` chooses a Haar measure on the completed
Weil group and its factor measures at the actual upper completions. For every
positive convolution power, the tensor of the powered upper tests is concordant
with the corresponding power of the initial lower test, with the same measures.
All actual local factors are smooth and compactly supported.

The proof uses `infiniteActualFactorConcordance` for the matching and
`infiniteWeilFactorSmoothing` for the factorization of convolution in the actual
coordinates. Pullback to the upper completions is smooth by
`isSmoothInfiniteLocalTest_unramified`. In the real and complex charts, smoothness
of convolution follows from `gardingKernelConvolution` and the Haar change of
variables under the chart isomorphisms.
