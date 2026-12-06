# Finite supports in colimits of chains of variable extensions

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.ChainPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B : ℕ → `GradedDPAlgebra R` be a chain with transitions `step n` such that each step is a set-variable divided power extension (Tag 0F4I): `IsSetVariableExtension` holds for `step n`, the variables `gen n j` of B (n + 1), indexed by `Jdx n`, and a positive degree `deg n`. Names are in `DividedPowers.TateResolution`.

- `setVariableChain_finite_support`: if a graded divided power algebra D receives compatible morphisms from all stages that together cover D, and a family TT of elements of D includes the images of all the variables, then every element of D lies in the finite variable stage generated over the image of B 0 by finitely many members of TT and their divided powers. `setVariableChain_mem_variableStageUnion` is the stagewise statement, proved by induction on n. `chainColimit_finite_support` is the case D = `chainColimit B step`, covered by `chainColimit_exists_stage`.
- `chainColimit_exists_gradedDPHom`: given a morphism B 0 ⟶ E and, for each variable `gen n j`, an element of E of degree `deg n`, there is a morphism `chainColimit B step` ⟶ E extending the first and sending each variable to its prescribed value; E may lie in any universe. The proof extends step by step with `IsSetVariableExtension.existsUnique_ringHom` and assembles the family with `chainColimit_existsUnique_lift`.

The mapping statement is existence only; the module docstring speaks of the colimit as free, but no uniqueness statement is proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/ChainPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
