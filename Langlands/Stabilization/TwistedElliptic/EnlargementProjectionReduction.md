# Comparing adelic homogeneous spaces by common projections

The topology and Borel measure in `AdelicPair.Measures` are specified by
open orbit charts and the Weil formula on each orbit. This module gives
an internal criterion for `EnlargementIndependenceStatement` of
[HomogeneousMeasureInputs](HomogeneousMeasureInputs.md). It uses the
cancellation of a common kernel in two Weil formulas from
[QuotientKernelCancellation](../../Analysis/Local/QuotientKernelCancellation.md).

## Projections on representatives

Let \(Q,P\) be connected enlargements for possibly different torus
resolutions of the same inclusion \(i:I\to G\) over a number field.
Write \(C=H_Q(\mathbb A_F)\) and \(B=H_P(\mathbb A_F)\).
`Q.Projects P` requires, for each invariant representative \(x\) in \(Q\),
a representative \(z\) in \(P\) and a continuous open homomorphism
\(p:C\to B\). The inverse image of the stabilizer of \(z\) must equal
the stabilizer of \(x\). For every \(g\in C\), the representatives \(xg\)
and \(z p(g)\) must present exactly the same adelic cosets of \(i\).
The homomorphism may depend on \(x\), and its image need only be open.

For any connected Tamagawa measures on the ambient groups and any
transported families on the two sets of stabilizers, `OpenProjection.SameKernel`
must hold at \(x,z\). Thus a single measure on \(\ker p\) serves both
for integrating on \(C\) over the image in \(B\) and for integrating on
the stabilizer of \(x\) over its image in the stabilizer of \(z\).
The integrals on the target use extension by zero off the image.
The condition concerns group measures alone.

## The reduction

`CommonProjectionStatement` asks for one enlargement \(Q\) projecting
to each of two given enlargements \(P,P'\) of the stable centralizer
of a quasi-semisimple rational point. Each projection has its own kernel
measure. Both projections can be tested with the same ambient measure
and transported family on \(Q\).

`EnlargementProjectionReductionStatement` asserts that this common
projection input, `ConnectedTamagawaStatement` and `AdelicTransportStatement`
imply `EnlargementIndependenceStatement`. The reason is local. Each
quotient of \(C\) by a stabilizer parametrizes an open subset of each
target orbit. The two presentations agree there, and the formula of
`OpenProjection.SameKernel.measure_chart` computes both masses from
one integral on \(C\). These subsets cover the coset space by
`adelicComparison`. Second countability in the first enlargement allows
one to extract a countable cover for the second. This criterion leaves
the existence of the common projections and the group normalizations
as hypotheses.
