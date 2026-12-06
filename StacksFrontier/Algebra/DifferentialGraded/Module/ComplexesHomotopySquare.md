# The homotopy quotient square for DG module morphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ComplexesHomotopySquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring with base, algebra and modules in the common universe used here. For the DG category of right DG A-modules, `DifferentialGradedModule.complexesHomotopySquare` gives equality of two functors from its category of closed degree-zero morphisms to its homotopy category. One takes the homotopy class directly; the other identifies closed degree-zero maps with DG module maps, takes their ordinary homotopy classes, and applies the comparison of homotopy categories. They agree on objects and both send each map to the class of the same underlying map.

`modulesHomotopySquareIso` and `complexesQuotientSquareIso` transpose the square across the equivalence for closed maps and the equivalence for homotopy classes respectively. The constructions use the counit and unit of those equivalences, so the transposed comparisons are natural isomorphisms rather than equalities.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ComplexesHomotopySquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
