# Induction along property-(P) filtrations

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPFiltrationInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be a right DG module over a DG algebra A over a commutative ring, with property-(P) filtration Fᵢ (a `PropertyPFiltration`). A predicate on DG modules holds on all Fᵢ if it is invariant under isomorphism, holds for every direct sum of shifts of the right regular DG module, and is closed under extensions in admissible short exact sequences (`DifferentialGradedModule.propertyPFiltration_stage_induction`). Apply the shift-sum condition at F₀, then extend by the presented successive quotients.

If the predicate is also closed under countable direct sums and under cokernels of admissible short exact sequences, then it holds on P (`propertyPFiltration_induction`). The telescope sequence is admissible short exact and has two copies of the direct sum of the stages followed by P; their universal property identifies each with the concrete direct sum (`PropertyPFiltration.nonempty_telescopeDirectSumObjIso`), so the cokernel condition applies. Closure under extensions alone is only used to obtain the finite stages.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPFiltrationInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
