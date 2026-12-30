# Recovering the subgroup formula from rational box masses

This is an internal reduction of `SpecialProjectionKernelStatement`.
Its geometric input `SpecialProjectionBoxStatement` concerns a projection of
two inner models at related points. It asks for a presentation of the kernel
by a central torus and for a transport test on each side with a compact
outside neighborhood of the identity. Both inner boxes must be measurable.
For every source stabilizer point, the set of kernel parameters translating
it into the source box must have mass $w(r)$ when its projection lies in
the target box, and zero otherwise. Each target stabilizer point in the
target box must lie in the adelic image. These conditions are required for sufficiently
small positive $r$.

Write $D,D'$ for the rational box masses in the tests, and $a,b$ for their
products of local trace ratios. The numerical condition asks that
$wD'/D$ tend to $a/b$ as $r$ decreases to zero. Here masses in a real ratio
are converted by `ENNReal.toReal`. The condition uses connected measures on
the two rational stabilizer models and the torus. It is independent of the
choice of transported stabilizer measures.

## Proof of the reduction

`IsTransport.all_limits` first fixes the rational measure supplied by
transport. The inner transport density hypothesis gives the same scalar
multiplying every test factor for this measure. Apply both limits to the
test and compact outside neighborhood supplied by transport. Uniqueness of
the limit and positivity of the factor give scalar one.

The identification of special points supplies special pairs for both
models, and the two cosets give admissibility of their representatives.
Thus for the transported masses $N,N'$ of the inner boxes the limits of
$N/D$ and $N'/D'$ are $a$ and $b$. Both ratios are eventually nonzero.
Consequently their denominators are eventually nonzero, and

$$
\frac{wN'}{N} = \frac{N'/D'}{N/D}\frac{wD'}{D} \longrightarrow 1.
$$

`cancel_box_limits` implements this step in the real numbers.

`ConnectedTamagawaStatement` supplies a measure on the central torus.
`ConnectedFiberAverageStatement` gives the ambient integration formula
using this measure, including a measurable fiber average extended by zero.
The closed stabilizers are locally compact and second countable. Right
invariance comes from the transport hypotheses for the stabilizer measures
and adelic unimodularity for the torus. Inversion invariance then follows
from Haar regularity. `OpenProjection.sameKernel_of_fiberTest` now applies
with the displayed limit and the fiber conditions. It yields both formulas
with one kernel measure.
