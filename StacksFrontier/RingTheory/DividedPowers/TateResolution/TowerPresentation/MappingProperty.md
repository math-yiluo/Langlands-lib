# Mapping out of set-variable graded divided-power extensions

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.TowerPresentation.MappingProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `IsSetVariableExtension.existsUnique_ringHom`: let `C` be a set-variable extension of `A` (`hC`) with variables `T j` of one positive degree `d`, and `D` a strictly graded-commutative graded `R`-algebra with divided powers `ε`, in any universe. A ring map `f : A →+* D` preserving degrees and divided powers, and elements `t j ∈ D` of degree `d`, give a unique ring map `G : C →+* D` with `G ∘ ι = f`, `G (T j) = t j`, preserving degrees and divided powers.
- `variableStageUnion` is the union of the finite variable stages, a subring containing the coefficients, the variables and their divided powers (`coefficient_mem_variableStageUnion`, `generator_mem_variableStageUnion`, `dpow_generator_mem_variableStageUnion`).
- `finiteVariableStage_congr_coefficient`: a stage depends on the coefficient map only through its image.
- `finiteVariableStage_map_mem_subring`: an algebra map sends a stage into any subring containing the images of the coefficients, of the variables of the stage and of their divided powers; `setVariableExtension_map_mem_subring`: the same for all of a set-variable extension, for a map compatible with divided powers.

The mapping property is proved stage by stage: on each finite stage a ring map with the prescribed values, preserving degrees and divided powers, is built by adding variables one at a time with the odd or even one-variable mapping property; such a map is unique, so maps on two stages agree on the stage of the union, and they glue to `C`. The target universe is free because only the predicate `IsSetVariableExtension` is used.

The module docstring also lists the mapping property of the colimit of the tower and of the lifted algebra, and finite support in the colimit; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/TowerPresentation/MappingProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 14 are kept. The 6 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.finite_support_of_tower`, `DividedPowers.TateResolution.liftAlgebra_exists_gradedDPHom`, `DividedPowers.TateResolution.mem_variableStageUnion`, `DividedPowers.TateResolution.towerColimit_exists_gradedDPHom`, `DividedPowers.TateResolution.towerColimit_finite_support`, `DividedPowers.TateResolution.towerStage_mem_stageUnion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
