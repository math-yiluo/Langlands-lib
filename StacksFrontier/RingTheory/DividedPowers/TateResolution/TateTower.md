# The Tate tower and its graded algebra colimit

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.TateTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

- `TateDatum` is a graded divided power algebra (`GradedDPAlgebra`, carrier in universe `max u v`) with an `R`-linear differential making it a differential graded algebra compatible with its divided powers; `tateDatumOfZeroDifferential` uses the zero differential. `TateStageData R n` adds a family `value` of degree-`n` cycles indexed by `kill`.
- `exists_tateStep`: adjoining to a Tate datum variables of degree `e + 1` indexed by `J`, with prescribed degree-`e` cycles as their differentials, gives a Tate datum that is a set-variable extension (`IsSetVariableExtension`) whose differential extends the old one and sends each variable to its cycle. It combines `exists_setVariableExtension_bundled` (Tag 0F4I) with `existsUnique_differential_setVariableExtension` (Tag 09PM). `tateStepDatum`, `tateStepHom` and `tateStepGenerator` choose these data.
- `tateNext` takes as the next family all homogeneous cycles of degree `n + 1` of the new stage, and `tateStage A₀` iterates from a base `A₀`, with components `tateAlgebra`, `tateDifferential`, `tateIndex`, `tateCycle`, `tateStep` and `tateGenerator`. Every step is a set-variable extension of degree `n + 1` (`tateStage_isSetVariableExtension`), is injective and commutes with the differentials; `tateGenerator_differential`: a new variable has differential its cycle; `exists_tateCycle_eq`: every homogeneous cycle of degree `n + 1` of stage `n + 1` is prescribed.
- `tateBase P I`: `P` in degree zero with zero differential and the elements of the ideal `I` as the cycles to kill (`exists_tateBase_cycle_eq`).
- `tateColimit` is the colimit of the tower, with `tateInclusion` (injective), `tateCoefficient` and `tateVariable`. `exists_tateInclusion_eq_of_mem_grade`: degree `m` of the colimit is the image of degree `m` of stage `m`; `mem_tateColimit_grade_zero_iff`: over `tateBase P I`, degree zero is the image of `P`. `tateColimit_exists_gradedDPHom`: a morphism out of the base and values of the right degrees for the variables extend to a morphism into a target in any universe.
- `exists_tateColimit_boundary_of_cycle` and `exists_tateColimit_boundary_of_base`: for any `R`-linear `D` on the colimit restricting to every stage differential, a homogeneous cycle of degree `n + 1` is `D` of an element of degree `n + 2`, and each prescribed base cycle is `D` of an element of degree 1. A cycle is pulled back to the stage of its degree, where it is still a cycle by injectivity, so it indexes a variable whose differential it is.

Since all cycles are killed, this gives the existence half of Tag 09PN only, not a degreewise finite resolution.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/TateTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 59 declarations of the source file 54 are kept. The 5 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.tateBase_algebra`, `DividedPowers.TateResolution.tateBase_differential`, `DividedPowers.TateResolution.tateCycle_cycle`, `DividedPowers.TateResolution.tateStage_succ`, `DividedPowers.TateResolution.tateStage_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
