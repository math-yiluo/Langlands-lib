# External direct sums as internally graded rings

Module `StacksFrontier.Algebra.DirectSum.ExternalGrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of abelian groups A i indexed by a type with decidable equality, `summand A i` is the range of the inclusion `DirectSum.of A i` of A i into ⨁ j, A j. `mem_summand_iff` characterizes membership by having such a representative, and `summandEquiv` identifies this image with A i, inverse to evaluation at i. `decomposeHom` applies the equivalences componentwise.

When the index has an additive monoid structure and the family has a graded ring structure, `gradedMonoid` places the unit in degree zero and products in the sum of the degrees. `decomposition` proves that the componentwise map is inverse to summing the inclusions, by induction on sums of homogeneous generators. Together they give `gradedRing` on the internal summands of the external sum; all three are global instances. The module docstring also lists the homogeneity of `DirectSum.of A i a` and a description of the irrelevant ideal by the degree-zero component; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DirectSum/ExternalGrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ExternalGrading.coe_decompose_apply`, `Stacks.ExternalGrading.decompose_of`, `Stacks.ExternalGrading.isHomogeneousElem_of`, `Stacks.ExternalGrading.mem_irrelevant_iff_degree_zero_eq_zero`, `Stacks.ExternalGrading.of_mem_irrelevant`, `Stacks.ExternalGrading.proj_zero_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
