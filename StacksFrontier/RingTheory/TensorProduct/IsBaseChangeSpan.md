# Generation after extension of scalars

Module `StacksFrontier.RingTheory.TensorProduct.IsBaseChangeSpan`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A base-changed module is spanned over the new ring by the images of elements of the original module.

`IsBaseChange.span_range_eq_top` applies to a linear map f from an R-module M to an S-module N, where S is a commutative R-algebra and the scalar actions on N form a tower. If `IsBaseChange S f` holds, the S-span of the range of f is the whole of N. Base-change induction proves this from membership of the generators and closure under scalar multiplication and addition.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/TensorProduct/IsBaseChangeSpan.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
