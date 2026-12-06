# Assembling a complete dévissage from stages

Module `StacksFrontier.RingTheory.Flat.CompleteDevissageChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Constructions that build a `Module.CompleteDevissage` (Tag 05HX) one stage at a time.

- `Module.DevissageStageData R r`: one stage over a prime `r` of `R`, made of `R`-algebras `A` and `B`, a finite `A`-module `M`, a finite map `toLeft : B → A`, and a `B`-linear map `alpha : (Fin multiplicity →₀ B) → M`, with `B` smooth over `R` with geometrically irreducible fibres, `rB` prime, and `alpha` bijective over the residue field of `rB`. `coker` is `M ⧸ range alpha`, as a `B`-module.
- `Module.DevissageStageData.Pointed`: the data of Tag 05HZ concerning one stage, namely a prime of `B` over `r` with purely transcendental residue extension, the unique prime of `A` above it, membership of the corresponding fibre point in the support of the fibre module, and equality of the relative dimension of `B` with the local dimension of that support there.
- `Module.CompleteDevissage.stages`: the stages of a dévissage.
- `Module.CompleteDevissage.ofStage`: a one-stage dévissage of `N` from a stage with surjective `alpha`, a surjection of finite presentation `S → A` and `N ≅ M`.
- `Module.CompleteDevissage.consStageData`: from such a stage and a dévissage over `B` of a module `N'` with `coker ≅ N'`, a dévissage of `N` with one more stage.
- `consStages` and `consPointed` prepend a stage, or its pointed data, to a family.

The lemmas `stepCount_ofStage`, `stages_ofStage`, `stepCount_consStageData`, `stages_consStageData_zero`, `stages_consStageData_succ`, `consStages_zero`, `consStages_succ`, `consPointed_zero` and `consPointed_succ` compute the length and the stages of these constructions; all hold by `rfl`.

## Watch for

The module docstring also announces pointed forms `Module.NonemptyCompleteDevissageAt.pointedStages`, `Module.NonemptyCompleteDevissageAt.ofStage` and `Module.NonemptyCompleteDevissageAt.cons`, which are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissageChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 64 declarations of the source file 57 are kept. The 7 left out are not needed by the results for which the extract is made: `Module.DevissageStageData.instFiniteAM`, `Module.DevissageStageData.instFiniteBM`, `Module.DevissageStageData.instGeometricallyIrreducibleMapOfHomBAlgebraMap`, `Module.DevissageStageData.instIsPrimeBMapRingHomAlgebraMap`, `Module.NonemptyCompleteDevissageAt.cons`, `Module.NonemptyCompleteDevissageAt.ofStage`, `Module.NonemptyCompleteDevissageAt.pointedStages`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
