# Local strictly perfect approximations with no terms above a degree

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.LocalApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (one universe for the space, the rings and the module sections) and let K be an object of the derived category of 𝒪_X-modules, with `[HasDerivedCategory.{d}]`. The theorem `exists_strictlyPerfect_approximation_boundedAbove` assumes m ≤ r, that K is m-pseudo-coherent (`IsPseudoCoherentFrom K m`) and that Hⁱ(K) = 0 for every i > r. It gives a complex C with Q(C) ≅ K such that every point x has an open neighbourhood U, a strictly perfect complex P of 𝒪_U-modules whose terms Pⁱ are zero for i > r, and a map α : P → C|_U with Hⁱ(α) an isomorphism for i > m and Hᵐ(α) an epimorphism. The vanishing above r is a vanishing of terms, not only of cohomology.

The proof starts from a local approximation α : P → C|_U given by pseudo-coherence. Cohomology vanishes above r on C|_U, hence on P. After shrinking U to an open V, the inclusion σ^{≥ r+1}P → P of the stupid truncation is null homotopic (Tag 08C7). Since this inclusion is an isomorphism in degrees r + 1 and r + 2, the degree-r cycles of P are a direct summand of a finite free module, and the canonical truncation of P in degrees ≤ r stays strictly perfect. The last step transports the statement from an open of X|_U to the corresponding open of X.

The helper `isIso_stupidTruncGEInclusion_f` states that σ^{≥ a}E → E is an isomorphism in every degree i ≥ a. The file cites Tag 08CC (Lemma 20.46.9) as a reference but attaches no tag to a declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/LocalApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
