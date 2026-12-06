# Relative Proj by gluing affine charts

Module `StacksFrontier.AlgebraicGeometry.Blowup.RelativeProjGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a scheme and `𝒜` a family of `ℕ`-graded rings indexed by the affine opens `U` of `S`, with ring maps from `Γ(S, U)` to the degree-zero parts (the comments call them identifications; they are not required to be isomorphisms) and restriction maps `𝒜 V → 𝒜 U` for `U ≤ V`. Each `Proj (𝒜 U)` is a scheme over `U`. If the restrictions make `Proj (𝒜 U)` the preimage of `U` in `Proj (𝒜 V)`, the charts glue to a scheme over `S`, the relative `Proj` of the family. The gluing is Mathlib's relative gluing over the cover of `S` by all its affine opens (Tag 01LH); this file supplies the gluing datum.

## Definitions

- `chartToOpen 𝒜 U b`: the structure morphism `Proj (𝒜 U) ⟶ U`, through `Spec` of the degree-zero part.
- `Data 𝒜` (structure): the degree-zero maps `base U : Γ(S, U) ⟶ 𝒜 U 0`, graded restriction maps `restrict` that are functorial, compatible with `base` and with the irrelevant ideals, and such that each induced `Proj (𝒜 U) ⟶ Proj (𝒜 V)` is an open immersion whose image is the preimage of `U`.
- `Data.functor`, `Data.natTrans`, `Data.gluingData`: the diagram `U ↦ Proj (𝒜 U)`, its map to the cover of `S`, and the relative gluing datum.
- `Data.relativeProj`, `Data.toBase`, `Data.chartι`: the glued scheme, its morphism to `S`, and the open immersion of each chart.

## Results

- `isoSpec_inv_homOfLE`: for affine opens `U ≤ V`, the inclusion is `Spec` of the restriction map, read through the affine identifications.
- `Data.commSq`, `Data.isPullback`: the chart morphisms lie over the inclusions of opens, and the squares are cartesian (from the open-immersion hypotheses).
- `Data.isPullback_chartι`, `Data.toBase_preimage_coe`: the chart over `U` is the preimage of `U` in the relative `Proj`.
- `Data.chartι_toBase`: the structure morphism restricts to each chart's own.

The module docstring also lists the statement that the charts cover the relative `Proj`; it is not in the file.

## Watch for

- The condition that the chart squares are cartesian is not a field of `Data`; the fields ask instead for the open-immersion property and the description of the image (the content of Tag 01NO), which are equivalent. Those fields are hypotheses of `Data`; the comments state that they are verified for the library's graded algebras in other files, where Tag 01NQ is attached. No tag is attached here.

## References

Tag 01LH, Tag 01NO, Tag 01NQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/RelativeProjGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Data.iSup_opensRange_chartι`, `Stacks.RelativeProj.Data.over`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
