# Composition of two derived tensor functors

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B, C be differential graded algebras over a commutative ring, all in one universe, N a differential graded (A, B)-bimodule and N′ a differential graded (B, C)-bimodule. If the derived-to-ordinary comparison for tensoring with N′ is invertible at the right B-module underlying N, `DifferentialGraded.Bimodule.derivedTensorFunctorCompTensorIso` identifies their composite derived tensor functor with derived tensoring by the composite (A, C)-bimodule `compTensor N N'`, the tensor product of N and N′ over B.

The comparison transformation `derivedTensorCompNatTrans` is obtained from the associativity isomorphism for plain tensor products on the homotopy categories (`ordinaryAssocNatTrans`) and the universal property of left derivation; it commutes with shift. Its invertibility under the hypothesis is `isIso_derivedTensorCompNatTrans`, proved by the dévissage of Tag 0FQE. Invertibility is tested first on shifts of the regular A-module (`isIso_derivedTensorCompNatTrans_app_shift_regularModule`): those shifts are left orthogonal to the acyclics, and the remaining comparison is the given one transported along the identification of tensoring a regular shift with shifting N. Coproducts and two-out-of-three in distinguished triangles (`isIso_derivedTensorCompNatTrans_app_sigma`, `derivedTensorCompNatTrans_twoOutOfThree`) extend the conclusion to the whole derived category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ3](https://stacks.math.columbia.edu/tag/0BZ3) | `derivedTensorFunctorCompTensorIso` | composition of the derived tensor functors |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
