# Totalizing presheaf tensor before sheafification

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The complex `tensorTotal` is obtained by taking the pointwise tensor bicomplex of the underlying module presheaves, forming its direct-sum total, and sheafifying degreewise. The maps `tensorTotalMap` are induced by pairs of maps of the complexes. A homogeneous local pure tensor `tensorTotalSection` of sections of Aᵗ and Bʳ, in degree t + r, first enters the presheaf total through the summand of the corresponding bidegree, then maps by the sheafification unit.

The construction `sheafifyLift` extends a map from any complex of module presheaves (for instance the presheaf tensor total `tensorTotalPresheaf`) into the underlying presheaf complex (`underlyingPresheafComplex`) of a complex of module sheaves to a map out of its degreewise sheafification, by the sheafification adjunction. The identities `sheafifyLift_unit` and `sheafifyLift_unit_apply` say that the lift restricts along the sheafification unit to the given map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
