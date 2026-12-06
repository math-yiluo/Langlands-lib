# The tensor-to-completion comparison

Module `StacksFrontier.RingTheory.AdicCompletion.FiniteFreeTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules M and N over a commutative ring R, `adicCompletionTensorMap` gives an R-linear map M̂⊗N→(M⊗N)̂, with both completions taken at the same ideal I. A pure tensor x⊗n maps to the image of x under the completion of m↦m⊗n (`adicCompletionTensorMap_tmul`). The module docstring also announces naturality of this map and its bijectivity when N is finite free; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/FiniteFreeTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `adicCompletionTensorMap_bijective_of_finite_free`, `adicCompletionTensorMap_bijective_of_pi`, `adicCompletionTensorMap_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
