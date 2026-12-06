# Charting maps to fibre-product spectra

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.ChartingLeg`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Dw be an inverse system of schemes W_k over a preorder K, τ₀ a cocone from the rings Γ(W_k, ⊤) to a ring R, and s : B ⟶ R. The charting composite is W_k ⟶ Spec Γ(W_k, ⊤) ⟶ Spec (B ×_R Γ(W_k, ⊤)), the second map being Spec of the second projection `Stacks.FibreProduct.snd`. `toSpecΓ_comp_SpecMap_snd_naturality` shows that for k ≤ k' it commutes with the transition W_{k'} ⟶ W_k and the map of spectra induced by the transition `Stacks.FibreProduct.diagramMap` of fibre-product rings; the proof combines naturality of `toSpecΓ` with the fact that this transition acts only on the second component.

`finiteType_localization_away_charting` assumes every W_k locally of finite type over the terminal scheme, and takes rings A k, open immersions γ k : W_k ⟶ Spec (A k) and elements b k l, for l : Fin n, whose standard opens lie in the image of γ k. It concludes that each localization of A k at b k l is a finitely generated ℤ-algebra, by `finiteType_localization_away_of_basicOpen_le` applied to γ k.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/ChartingLeg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
