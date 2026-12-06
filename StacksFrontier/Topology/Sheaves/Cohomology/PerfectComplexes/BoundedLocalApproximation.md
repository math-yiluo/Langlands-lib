# Perfectness from Tor amplitude and pseudo-coherence

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.BoundedLocalApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, with derived categories of 𝒪_X-modules and of 𝒪_U-modules for every open U, all with one hom universe d.

## Main results

- `isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom` (Tag 08CP): let E be an object of D(𝒪_X) and a ≤ b integers. If E has Tor amplitude in [a, b] (`HasTorAmplitude X E a b`) and is (a − 1)-pseudo-coherent (`AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom E (a - 1)`), then E is perfect in the sense of `Stacks.Cohomology.PerfectComplexes.IsPerfect`.
- `isFlat_opcycles_of_isZero_X`: let P be a complex of flat 𝒪_X-modules with Pⁱ = 0 for i < a − 1 and for i > b, such that the canonical truncation τ^{≥a}P has Tor amplitude in [a, b]. Then the opcycles of P in degree a, Coker(P^{a−1} → Pᵃ), is flat. It is the lemma `isFlat_opcycles_of_hasTorAmplitude_truncGE` of an imported file, with its concentration conditions given as vanishing of terms instead of instances.
- `exists_isDirectSummandOfFiniteFree_opcycles`: let Q be a strictly perfect complex on an open U with Qⁱ = 0 outside [a − 1, b] and with τ^{≥a}Q of Tor amplitude in [a, b]. Then every point of U has an open neighbourhood V such that the degree-a opcycles of Q|_V is a direct summand of a finite free module. The opcycles are flat by the previous lemma and of finite presentation, so Tag 08BL applies.

For the main theorem, the pseudo-coherence and the vanishing of the cohomology of E above b (from the Tor amplitude) give a representative C of E with local strictly perfect approximations P → C|_U without terms above b. The brutal truncation σ^{≥a−1}P stays strictly perfect and still approximates above a − 1, and τ^{≥a}σ^{≥a−1}P is isomorphic to E|_U in the derived category, so the restricted Tor amplitude reaches it. The last lemma then gives the hypothesis of the truncation criterion `isPerfect_of_local_approximation_of_opcycles` of an imported file, which concludes.

## Watch for

The category of 𝒪_X-modules is written in two ways, `OXMod X` and `Modules X` of the derived pullback files; they agree by definition, and `isFlat_opcycles_of_isZero_X` is stated at the second. The hypothesis uses the pseudo-coherence predicate of the namespace `AlgebraicGeometry.RingedSpace`, and the conclusion the perfectness of `Stacks.Cohomology.PerfectComplexes`. SGA 6 I 5.8 is listed below for the main theorem.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CP](https://stacks.math.columbia.edu/tag/08CP) | `isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.8 | `isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom` | (ii) ⟹ (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/BoundedLocalApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
