# The regular right differential graded module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.EvaluationAtOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra B over a commutative ring R, `DifferentialGradedModule.regularModule` equips B with its regular right DG module structure. Its grading and differential are exactly those of B, and the right action is multiplication in B. The graded action and module Leibniz rule are the algebra's graded multiplication and Leibniz rule, expressed using a left action of Bᵐᵒᵖ. The construction does not require B to be commutative. The module docstring also describes the evaluation-at-one isomorphism for a homomorphism of DG algebras; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/EvaluationAtOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
