# Comparing three open-immersion restrictions

Module `StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.Generic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given open immersions `p₁ : Y → Z`, `p₂ : Z → X`, and `p₃ : Y → X` with `p₃ = p₂ ∘ p₁`, direct restriction and iterated restriction of a module are canonically isomorphic (`legPairIso`). On each open of `Y`, that isomorphism acts (`legPairIso_hom_val_app`) by the restriction map for the equality between the direct image and the iterated image of the open.

With three supplied module isomorphisms comparing the restrictions, `legEndo` first undoes the outer comparison, identifies the two restrictions, and applies the two comparisons through the middle module. Naturality identifies its action on the image of an upstairs section with the two-step comparison (`legEndo_app_hom_app`, `chartLeg_comp_eq`). If the endomorphism is the identity, then the two-step comparison equals the direct one on sections over all suitable opens (`isEvalComposite_of_legEndo_eq_id`). This criterion does not assume or prove that a given geometric comparison satisfies the identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/Generic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
