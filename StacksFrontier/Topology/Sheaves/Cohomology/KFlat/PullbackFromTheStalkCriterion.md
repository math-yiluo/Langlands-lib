# Pullback of K-flat complexes along a morphism of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.PullbackFromTheStalkCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with one universe. `Stacks.SheafOfModules.KFlatPullback.stalkCriterion` proves the hypothesis `StalkCriterion` with no assumptions: both of its implications are `Stacks.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise`, the stalk criterion for K-flatness (Tag 06YB), applied to the structure sheaf.

`kFlat_pullback_unconditional` (Tag 06YC) follows from `kFlat_pullback_of_stalkCriterion`: if K is a K-flat complex of 𝒪_Y-modules (`Stacks.SheafOfModules.IsKFlat`), its degreewise pullback f^*K is a K-flat complex of 𝒪_X-modules. `kFlat_modulePullback_unconditional` is the same statement with the pullback written as `StacksDraft.KFlat.modulePullback` and K-flatness as `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`.

The module docstring lists the two theorems as `kFlat_pullback` and `kFlat_modulePullback`, the names of their conditional forms in `PullbackOnRingedSpaces`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YC](https://stacks.math.columbia.edu/tag/06YC) | `kFlat_pullback_unconditional` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/KFlat/PullbackFromTheStalkCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
