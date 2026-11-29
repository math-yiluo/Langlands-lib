# Independent field universes in the stable cuspidal spectral comparison

`cyclicStableCuspidalSpectralComparison_of_sameUniverse` derives the
stable cuspidal spectral comparison at independent field universes from
the comparison with both fields in the base field's universe. Both
carrier universes stay arbitrary.

`exists_algEquiv_baseUniverse` supplies an isomorphic extension in the
base field's universe. Conjugation carries the cyclic generator to the
new field. Extending the algebra isomorphism to a tensor product
preserves the cyclic coordinates at each split place. Arithmetic
pullback transports the cuspidal realization, its unitary character,
and the supplied presentation, including the supercuspidal local
components and the admissible irreducible component at the unique place.
The composition of arithmetic transports preserves stability under the
conjugate generator.

The lower family and its traces stay fixed. Reindexing its witnessing
spectral systems and transporting the upper system back preserve weak
base change. `finiteTensorMap_congr_apply` identifies the two upper local
components after tensor extension and completion. The regular norm
trace transport then carries the intertwiner, upper Haar measure and
trace identity back along the tensor algebra isomorphism.

The field replacement uses the same argument as
`cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse`. Here the split
coordinates and stability of the upper class are transported, and the
local comparison keeps a finite family of lower characters.
