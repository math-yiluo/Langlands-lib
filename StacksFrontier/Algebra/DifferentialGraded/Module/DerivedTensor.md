# A criterion for deriving tensor with a dg bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a differential graded (A, B)-bimodule N over differential graded algebras over a commutative ring. The functor `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory` tensors with N on the homotopy category of A-modules and then localizes the target at quasi-isomorphisms. The construction uses the same universe for the base ring, algebras and modules.

The theorem `tensorFunctorToDerivedCategory_hasLeftDerivedFunctor_of_resolutions` assumes that every differential graded A-module M admits a quasi-isomorphism P → M whose image in the homotopy category is left orthogonal to acyclic objects. The general left-orthogonal resolution criterion then gives a total left derived functor, as a right Kan extension along localization. The resolutions are a hypothesis. The module docstring also lists left derivability in the pro-object sense of Tag 05SV; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory_isLeftDerivable_of_resolutions`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
