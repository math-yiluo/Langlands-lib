# Planning and realizing a shrinking of a pointed dévissage chain

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.ShrinkingFinalTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The function `finalTargetScheme` reads the final smooth target of a pointed dévissage chain. A `ShrinkingPlan` specifies compatible principal opens recursively along that chain, ending with a prescribed open of the final target. Its `exists_sections` lemma extracts the principal sections cutting out the base and source opens, with their pointed containment and inclusion over the base.

The operation `ShrinkingPlan.restrict` decreases the base to a smaller principal neighbourhood of the distinguished point and intersects the source with its inverse image. The formal relation `FinalTargetIsBaseRestriction` records the effect on the final smooth target. Given a plan over `S'` and `X'` with `f x = s`, `s ∈ S'`, `x ∈ X'` and `X' ≤ f⁻¹(S')`, and a quasi-coherent module of finite type on `X'` isomorphic to the restriction of `F`, `realizes_shrinkingPlan` (Stacks 05HM (2)) constructs a pointed chain for that module over `S'` that is a stagewise standard restriction of the original one (`PointedChainIsStandardRestriction`) and whose last smooth open is `W` cut down to `S'`; it restricts the stages one by one, passing the cokernel identifications to the next stage. `pointedStage_map_y` says that the distinguished point of a pointed stage lies over `f x`. This is a realization theorem for supplied shrinking data. The distinguished point of the final target, the existence of a plan with a prescribed principal open at the last stage, and the resulting standard shrinking with prescribed final smooth open are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingFinalTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 11 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_shrinkingOpens_of_pointedStage`, `AlgebraicGeometry.exists_shrinkingPlan`, `AlgebraicGeometry.exists_standardShrinking_finalTarget`, `AlgebraicGeometry.finalTargetPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
