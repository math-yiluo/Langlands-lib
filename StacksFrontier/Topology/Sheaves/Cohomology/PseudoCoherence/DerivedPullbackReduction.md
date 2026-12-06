# Pseudo-coherence under derived pullback: reduction to the complex level

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedPullbackReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : (X, 𝒪_X) → (Y, 𝒪_Y) be a morphism of ringed spaces, both with space, rings and modules in one universe u, and m ∈ ℤ. Derived categories are Mathlib's `HasDerivedCategory.standard`, made a local instance, and Lf^* is `derivedPullback f`.

`isPseudoCoherentFrom_derivedPullback_of_complexLevel` proves Tag 09U7 under a hypothesis: if for every K-flat complex P of 𝒪_Y-modules that is m-pseudo-coherent as a complex the degreewise pullback f^*P is m-pseudo-coherent as a complex, then Lf^*E is m-pseudo-coherent for every m-pseudo-coherent E ∈ D(𝒪_Y). The proof takes a complex K representing E that is m-pseudo-coherent and a K-flat resolution P → K, a quasi-isomorphism (Tag 06YS); P is m-pseudo-coherent by Tag 08CC part (2), and since P is K-flat, Lf^*E is isomorphic to the class of f^*P. The hypothesis carries the geometric content; the module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedPullback` proves it for every f and so removes it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedPullbackReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
