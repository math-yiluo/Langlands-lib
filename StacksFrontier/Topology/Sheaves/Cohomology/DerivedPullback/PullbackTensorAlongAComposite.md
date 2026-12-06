# Compatibility of tensor comparison with composite pullback

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorAlongAComposite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms of ringed spaces `f : X → Y`, `g : Y → Z`, and sheaves of `𝒪_Z`-modules `A, B`, `comparison_comp` identifies two maps from `f^*g^*(A ⊗ B)` to `(g ∘ f)^*A ⊗ (g ∘ f)^*B`. One first composes the pullbacks and then compares with the tensor; the other applies the tensor comparisons for g and f in succession and composes the pullbacks on each factor.

Here the composition isomorphism is the mate of the pushforward composition isomorphism. The lemma `modulePullbackComp_unit` computes that mate on adjunction units, and `modulePullbackComp_hom_app_pullbackUnit` reads the equality on local sections. By the pullback and tensor adjunctions it suffices to compare on images of local pure tensors, where the unit formula gives the equality. The result concerns ordinary pullback of sheaves of modules, not derived pullback.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorAlongAComposite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
