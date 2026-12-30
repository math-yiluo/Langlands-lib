# The diagonal factor of the rational base point

`rationalCommutators` proves
[`RationalCommutatorsStatement`](RationalCommutators.md) by applying
the [aligned commutator criterion](AlignedCommutatorsProof.md) with
[`enlargedCorrection`](EnlargedCorrectionProof.md). The adjusted
geometric map is the original inner comparison conjugated by the
aligning element. On the original torus it agrees with the aligned
torus isomorphism.

For each Galois element, take a geometric point representing the
diagonal stable cover factor $k_\sigma$. Pull it back through the
geometric comparison on the stable covers. This gives the required
source point because evaluation commutes with diagonal inclusion.
The two cover squares identify its projected image under the adjusted
geometric map.

By `geomIso_transport_smul`, the translated cochain implements the
Galois discrepancy of the adjusted map. In the enlargement its diagonal
image factors as $b_\sigma\,\pi(k_\sigma)\,s_\sigma$, with inclusions
understood. The last factor lies in the enlarged torus and commutes with
the input. The first comes from the centre of the auxiliary group and
lies in the original torus by `enlargementCentre`, so it commutes with
the output. Cancelling these factors and using injectivity of diagonal
inclusion gives the required conjugation formula for $\pi(k_\sigma)$.
Only diagonality of $k_\sigma$ and the factorization equation are used
from the base point data. The additional defect and cover Galois
identities in `Covers.Base` enter the product calculation separately.
