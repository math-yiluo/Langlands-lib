# Exactness of tensoring by an invertible module

Module `StacksFrontier.AlgebraicGeometry.AmpleCohomologicalCriterion.Twist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme, tensoring a module sheaf on the right by a fixed module sheaf is additive and preserves zero morphisms. If the fixed module is invertible, this functor is an autoequivalence, and `Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight` shows that it takes every short exact sequence to a short exact sequence.

The short exact sequence is supplied as input: the subobject sequences `0 → I' → I → I/I' → 0` and their twists by `N` announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/Twist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AmpleCohomologicalCriterion.shortExact_map_subobjectShortComplex`, `Stacks.AmpleCohomologicalCriterion.shortExact_subobjectShortComplex`, `Stacks.AmpleCohomologicalCriterion.subobjectShortComplex`, `Stacks.AmpleCohomologicalCriterion.tensorRightFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
