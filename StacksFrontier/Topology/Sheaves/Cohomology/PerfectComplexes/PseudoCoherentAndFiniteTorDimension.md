# Perfect objects are exactly the pseudo-coherent ones of locally finite Tor dimension

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PseudoCoherentAndFiniteTorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, and E an object of D(𝒪_X), the derived category of a `HasDerivedCategory` instance in a universe d. `IsPerfect E` says that E is the image of a perfect complex (Tag 08CM). `LocallyHasFiniteTorDimension X E` asks for an open covering X = ⋃ Uᵢ such that the derived restriction of E to each open subspace Uᵢ has Tor amplitude in some interval [a, b]: its derived tensor product with every module placed in degree 0 has no cohomology outside [a, b], for the derived tensor product of the ringed site of opens.

## Main results

- `isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension` (Tag 08CQ): E is perfect if and only if it is pseudo-coherent and locally has finite Tor dimension. Its halves are `isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect` and `isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension`; the first is assembled from `isPseudoCoherent_of_isPerfect` and `locallyHasFiniteTorDimension_of_isPerfect`.
- `exists_bounds_of_isStrictlyPerfect`: for a strictly perfect complex P there are integers a ≤ b with Pⁱ = 0 for all i outside [a, b].
- `isPseudoCoherent_iff_isPseudoCoherent'`: the two pseudo-coherence predicates of the library, `PseudoCoherence.IsPseudoCoherent` and `IsPseudoCoherent`, written with two restriction functors that are the same pushforward, are the same proposition (`Iff.rfl`).

Pseudo-coherence of a perfect object is an imported lemma: a perfect complex receives near every point a quasi-isomorphism from a strictly perfect complex. For the Tor dimension, on a member U of the covering that witnesses perfectness, the derived restriction of E is isomorphic to the image of a strictly perfect complex P; the terms of P are direct summands of finite free modules, hence flat, and P vanishes outside some [a, b], so an imported lemma gives Tor amplitude in [a, b]. For the converse, perfectness is local on X (imported). Near a point, take a member U of the covering and an interval [a, b] of Tor amplitude of E|_U, widened to [min a b, max a b] so that it is nonempty. E|_U is (min a b − 1)-pseudo-coherent, since pseudo-coherence passes to an open subspace, and the criterion of Tag 08CP from an imported file makes E|_U perfect.

## Watch for

In the forward half the derived categories of the open subspaces carry arbitrary `HasDerivedCategory` instances in a universe d'. In the converse and in the equivalence they are Mathlib's `HasDerivedCategory.standard`, made a local instance, so there `LocallyHasFiniteTorDimension` is read in those derived categories; the derived category of X stays arbitrary. Restriction to an open is made exact by local instances. The module docstring also announces Tag 08CS, which is not in the file; it cites Tags 08CP, 08CE, 08CK, 08CI, 08CC and 08C4 besides.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CQ](https://stacks.math.columbia.edu/tag/08CQ) | `isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect` | (1) implies (2) |
| [08CQ](https://stacks.math.columbia.edu/tag/08CQ) | `isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension` | (2) implies (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.8.1 | `isPseudoCoherent_of_isPerfect` | partial |
| SGA | 6 I 5.8.1 | `locallyHasFiniteTorDimension_of_isPerfect` | partial |
| SGA | 6 I 8.5 | `locallyHasFiniteTorDimension_of_isPerfect` | Clause, special case |
| SGA | 6 I 5.8.1 | `isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect` | necessity |
| SGA | 6 I 8.5 | `isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect` | special case |
| SGA | 6 I 5.8.1 | `isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension` | sufficiency |
| SGA | 6 I 5.8.1 | `isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension` | special case |
| SGA | 6 I 8.5 | `isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/PseudoCoherentAndFiniteTorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.TorAmplitude.isPerfect_of_biprod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
