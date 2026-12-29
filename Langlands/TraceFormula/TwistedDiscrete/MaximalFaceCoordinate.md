# Real cutoff coordinates for maximal standard parabolics

A member $S$ of `maximalCutoffFaces` omits one simple root $\alpha$ from the full set $\Delta$. The standard parabolic index is `maximalFaceIndex` and the omitted root is `maximalFaceRoot`. The relative simple roots for this parabolic form the singleton $\{\alpha\}$, so its relative coroot coordinate space is canonically a copy of the real line. The ambient relative rank is unrestricted.

`maximalBoundaryPoint` is the product of the relative split point with coordinate $t$, a norm-one Levi point and a point of the Iwasawa compact. The fundamental weight $\omega_\alpha$ applied to its minimal height is $t$. Consequently the chamber cutoff at truncation parameter $T$ is the indicator of $t>\omega_\alpha(T)$.

## Proof

The cardinality of the difference $\Delta\setminus S$ is one by the defining filter. Membership in the relative simple roots is exactly membership in this difference. In the minimal height chart the Levi contribution lies in the coroot subspace killed by the omitted weight, and the weight on the relative split vector returns its coordinate. Independence of the weight from the choice of reflection data identifies the chart weight with the truncation weight. The unique inequality defining the dual chamber now gives the strict half-line.

`maximalFace_integral` and `maximalFace_integrable` use the volume-preserving equivalence for a real function on a singleton index type. The change to the coordinate $t$ introduces no extra constant. The Haar normalization and modular density of the parabolic integral remain separate.
