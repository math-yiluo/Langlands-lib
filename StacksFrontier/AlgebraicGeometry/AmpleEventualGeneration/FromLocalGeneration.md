# Eventual generation from local generation hypotheses

Module `StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.FromLocalGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module P, a generated twist F ⊗ P^⊗a stays generated in degree a+b when P^⊗b is generated (`IsFinGen.tensor_tensorPow_add`), hence in degree a+tr for every natural r when P^⊗t is generated (`IsFinGen.tensor_tensorPow_add_mul`). Thus `exists_nat_isFinGen_tensor_tensorPow` makes an integer generated twist of any finite-type quasi-coherent F nonnegative if t ≥ 1 and P^⊗t is generated.

For ample L, `isEventuallyFinGenPowers_of_isLocallyFinGenAfterSomeTwist` requires the local generation-after-twisting property for each positive power of L. It chooses a positive generated power, applies the local-to-global twist result for that power, and applies the residue-class criterion by twisting each L^⊗j. The local generation property is an explicit hypothesis. Clauses (7) and (8) of Tag 01Q3, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleEventualGeneration/FromLocalGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AmpleEventualGeneration.isEventuallyGloballyGenerated_of_isLocallyFinGenAfterSomeTwist`, `Stacks.AmpleEventualGeneration.isQuotientOfNegativeTwists_of_isLocallyFinGenAfterSomeTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
