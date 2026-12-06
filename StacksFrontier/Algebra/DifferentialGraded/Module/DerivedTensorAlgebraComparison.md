# The derived comparison to a triple tensor product

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorAlgebraComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras A, B and C over a common commutative ring R, all in one universe, `DifferentialGraded.baseChangeModule` regards A ⊗ᵣ B as a right B-module, and `baseChangeBimodule` regards B ⊗ᵣ C as a (B, C)-bimodule. The file also defines restriction of the right action of a bimodule along a differential graded algebra map (`DifferentialGraded.Bimodule.restrictRight`).

The map `comparisonHom` from their ordinary relative tensor product to (A ⊗ᵣ B) ⊗ᵣ C sends a pure tensor s ⊗ (b ⊗ c) to (s · (1 ⊗ b)) ⊗ c (the balanced bilinear map `comparisonBilinear`). The reverse map `comparisonInv` sends s ⊗ c to s ⊗ (1 ⊗ c). The proofs check grading, differentials and module actions, using the signed tensor differential on homogeneous terms; balancing and the tensor universal property give the forward map. The two pure-tensor identities prove `tripleTensorIso` in differential graded right C-modules.

`derivedTensorBaseChangeComparison` is the derived-to-ordinary comparison evaluated at the base-change module, followed by this ordinary isomorphism in the derived category. It does not assert that the derived comparison is invertible.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ4](https://stacks.math.columbia.edu/tag/0BZ4) | `tripleTensorIso` | the identification of the plain tensor products |
| [0BZ4](https://stacks.math.columbia.edu/tag/0BZ4) | `derivedTensorBaseChangeComparison` | the canonical map in D(C, d) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorAlgebraComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 47 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGraded.baseChangeBimodule_op_smul`, `DifferentialGraded.baseChangeModule_d`, `DifferentialGraded.baseChangeModule_op_smul`, `DifferentialGraded.tensorCompFunctor_obj_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
