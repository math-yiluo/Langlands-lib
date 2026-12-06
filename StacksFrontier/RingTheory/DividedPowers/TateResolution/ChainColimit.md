# Colimits of chains of graded divided power algebras

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.ChainColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B : ℕ → `GradedDPAlgebra R` be a chain with transition morphisms `step n : B n ⟶ B (n + 1)` of graded divided power algebras over a commutative ring R; names are in `DividedPowers.TateResolution`. `chainMap` is the composite B m ⟶ B k for m ≤ k, built with `Nat.leRec` (`chainMap_self`, `chainMap_succ`, `chainMap_trans`). The chain is reindexed as a directed system over `Finset ℕ` by S ↦ B (S.sup id) (`chainStage`, `chainDirectedSystem`), and `chainColimit` is its graded direct limit, with structure maps `chainColimitInclusion n : B n ⟶ chainColimit`, compatible with `step` (`chainColimitInclusion_step`).

- `chainColimit_exists_stage`: every element of the colimit is the image of an element of some stage; `chainColimit_mem_grade_iff`: it is homogeneous of degree m exactly when it is the image of a homogeneous element of degree m of some stage.
- `chainColimitInclusion_dpow`: the structure maps commute with divided powers on the positive even part.
- `chainColimitInclusion_injective`: if every `step n` is injective, so is every structure map (via `chainMap_injective`).
- `chainColimit_existsUnique_lift`: a family of morphisms B n ⟶ D compatible with the `step` maps extends uniquely to a morphism from the colimit; `chainColimit_existsUnique_addHom` is the same for additive maps into an abelian group, as needed for derivations.

The proofs reduce to the corresponding statements for the colimit over finite sets, using that the stage {n} is B n up to `chainMap`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/ChainColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 26 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.chainStageInclusion_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
