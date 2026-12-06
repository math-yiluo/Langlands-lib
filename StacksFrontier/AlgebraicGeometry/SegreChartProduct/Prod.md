# The product cover and an isomorphism criterion for the Segre projection

Module `StacksFrontier.AlgebraicGeometry.SegreChartProduct.Prod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `X`, `Y` index the variables. If a morphism `f` from the Proj of the Segre product into a fibre product `Proj R[X] ×_T Proj R[Y]` has the glued projections `projLeftGlued`, `projRightGlued` as components, then the inverse image under `f` of `pr₁⁻¹D₊(xᵢ) ⊓ pr₂⁻¹D₊(yⱼ)` is the chart `D₊(xᵢyⱼ)` (`Stacks.AlgebraicGeometry.SegreChartProduct.preimage_pullbackOpens_of_lift`, from `preimage_inf_basicOpen_eq`).

Over `ℤ` (as `ULift ℤ`) with `n + 1` and `m + 1` variables, the components of `segreProd n m` are the two glued projections (`segreProd_fst`, `segreProd_snd`, by `pullback.lift_fst`/`lift_snd`). `segreProdTargetOpen n m (i, j)` is the open `pr₁⁻¹D₊(xᵢ) ⊓ pr₂⁻¹D₊(yⱼ)` of the target; these opens cover it (`iSup_segreProdTargetOpen_eq_top`), and the preimage of each is `D₊(xᵢyⱼ)` (`segreProd_preimage_segreProdTargetOpen`).

`isIso_segreProd_of_restrict`: if the restriction of `segreProd n m` over every `segreProdTargetOpen n m p` is an isomorphism, then `segreProd n m` is an isomorphism, since being an isomorphism is Zariski-local on the target. The chartwise isomorphism is a hypothesis here. The module docstring names the second main result `segreProd_preimage_pullbackOpens` and lists the cover and the locality step as missing; the file has both, under the names above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreChartProduct/Prod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SegreChartProduct.exists_segreEmbedding_of_isIso_restrict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
