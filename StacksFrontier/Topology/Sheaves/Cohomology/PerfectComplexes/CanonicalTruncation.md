# Canonical truncation and perfectness

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.CanonicalTruncation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file proves the formal half of Tag 08CP: a complex with no cohomology below a that is locally approximated in degrees ≥ a by a strictly perfect complex is perfect once the degree-a opcycles Coker(P^{a−1} → Pᵃ) of the approximation is locally a direct summand of a finite free module. Truncation is Mathlib's canonical truncation τ^{≥a} (`CochainComplex.truncGE`), whose degree-a term is that cokernel.

## Main results

- `quasiIso_truncGEMap`: in any abelian category, a map of complexes that is an isomorphism on Hⁱ for every i ≥ n becomes a quasi-isomorphism after τ^{≥n}.
- `isDirectSummandOfFiniteFree_of_isZero`: a zero 𝒪_X-module is a direct summand of a finite free one (of rank 0).
- `isStrictlyPerfect_truncGE`: if P is strictly perfect and its degree-a opcycles is a direct summand of a finite free module, then τ^{≥a}P is strictly perfect.
- `isPerfectComplex_of_local_truncGE`: let K be a complex of 𝒪_X-modules with Hⁱ(K) = 0 for i < a. If every point has an open neighbourhood U, a strictly perfect complex P on U whose degree-a opcycles is a direct summand of a finite free module, and a map α : P → K|_U that is an isomorphism on Hʲ for j ≥ a, then K is perfect (`Stacks.Cohomology.PerfectComplexes.IsPerfectComplex`). Over U the truncations give a roof τ^{≥a}P → τ^{≥a}(K|_U) ← K|_U of quasi-isomorphisms, and local roofs assemble by `isPerfectComplex_of_local_roofs` of an imported file.
- `isPerfectComplex_of_local_truncGE_of_shrink`: the same, with the condition on the opcycles only required on a neighbourhood V of each point of U, for P|_V. The previous result is applied on each U, and perfectness is local.
- `isPerfect_of_local_truncGE_of_shrink`: under the same hypotheses, Q(K) is perfect in D(𝒪_X).
- `isPerfect_of_local_approximation_of_opcycles`: for an object E of D(𝒪_X) with Hⁱ(E) = 0 for i < a and a complex K with Q(K) ≅ E, the same local data, with α an isomorphism on Hʲ for j > a − 1, make E perfect. This form takes the data of (a − 1)-pseudo-coherence unchanged.

## Watch for

X is a ringed space whose space, rings and modules share one universe u, and restriction is `restrictComplex` of the namespace `AlgebraicGeometry.RingedSpace.PseudoCoherence`. The statements about D(𝒪_X) hold for any model of the derived category. The input that the opcycles are locally direct summands, which uses Tor amplitude, is not proved here. The module docstring lists one more statement about D(𝒪_X), without shrinking, that the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/CanonicalTruncation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.PerfectCanonicalTruncation.isDirectSummandOfFiniteFree_opcycles_of_d_eq_zero`, `Stacks.Cohomology.PerfectCanonicalTruncation.isPerfect_of_isStrictlyPerfect_of_isZero_X`, `Stacks.Cohomology.PerfectCanonicalTruncation.isPerfect_of_local_truncGE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
