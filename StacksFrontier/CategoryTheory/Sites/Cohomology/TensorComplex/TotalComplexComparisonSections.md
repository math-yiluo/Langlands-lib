# The totalization comparison on local pure tensors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplexComparisonSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `tensorTotalIsoTensorComplex_inv_tensorComplexSection` identifies the homogeneous local pure tensors used in the two total tensor constructions. The inverse comparison takes a tensor formed by first sheafifying its bidegree summand to the tensor formed by first including the presheaf tensor in the total and then sheafifying. This follows by computing the comparison on the summand inclusion and the sheafification unit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparisonSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
