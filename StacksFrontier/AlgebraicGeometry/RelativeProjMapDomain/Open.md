# Open charts of a relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjMapDomain.Open`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf graded algebra `B` on `S`, `AffineOpen S` indexes opens with a proof of affineness. For relative Proj data, `isOpenImmersion_chart_affineOpen` makes each chart over such an open an open immersion, and `iSup_toBase_preimage_eq_top'` says that the inverse images of all affine opens cover the scheme.

For affine opens `U ⊆ V`, `isOpenImmersion_projInclusionMap` makes the transition from the chart over `U` to the chart over `V` an open immersion. The transition square is cartesian, so `opensRange_projInclusionMap` identifies its range with the preimage in the chart over `V` of `U` as an open of `V`; `opensRange_homOfLE`, used in the proof, says that for opens `U ≤ V` of any scheme the range of the inclusion of `U` in `V` is the preimage of `U` under the inclusion of `V`.

The identities `chart_comp_toBase` and `toBase_chart_apply` express, as morphisms and on points, that for the relative Proj `relativeProj B` the structure map on each chart factors through its affine open of the base.

The module docstring announces the open subscheme `U(ψ)` of Tag 07ZG attached to a homomorphism of graded algebras, its affine-local characterization and its uniqueness; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.1 | `isOpenImmersion_projInclusionMap` | Open-immersion clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/Open.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.chart_image_chartDomain_mono`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.chart_preimage_relativeMapDomain`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.relativeMapDomain`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.relativeMapDomain_unique`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.chart_transition_apply`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.exists_projInclusionMap_eq`, `Stacks.AlgebraicGeometry.RelativeProjMapDomain.toBase_chart_mem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
