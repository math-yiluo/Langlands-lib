# Smoothness of archimedean tensor tests

`IsSmoothInfiniteLocalTest` expresses real smoothness of a test on an actual infinite
completion. It uses the real matrix units at a real place and the complex matrix units,
viewed as a real manifold, at a complex place.

`ArchimedeanTensorSmoothStatement` places the product of compact smooth local tests in
`ArchimedeanGL.SmoothCompactKernel`, with the same pointwise values as the original
compact tensor. In the mixed real and complex coordinates of the infinite adelic group,
each local factor is the composition of the corresponding smooth projection and the
local smooth function. Their finite product is smooth. Compact support is inherited
from the compact tensor over the actual completions.
