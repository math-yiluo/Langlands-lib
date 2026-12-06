# Derived tensor comparison in the second variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBaseChangeSecondVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B, C be differential graded algebras over a commutative ring R, all in one universe. The second-variable induction studies, at a fixed right B-module M, when the comparison from derived to ordinary tensor product is invertible. It starts with the (B, C)-bimodule B ⊗ᵣ C and propagates invertibility to any bimodule with a property-(P) filtration. The comparison is tested on the ordinary tensor product of a fixed left-orthogonal resolution ρ : W → M, read in D(C) as the transformation `tensorBimoduleDerivedNatTrans`. Direct sums, shifts, and admissible short exact sequences in the bimodule variable preserve the required quasi-isomorphism (`isIso_tensorBimoduleDerivedNatTrans_app_of_propertyP`), yielding `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_of_second_propertyP`.

`baseChangeDevissage` combines the second-variable and first-variable inductions into the hypothesis `BaseChangeDevissage` of `derivedTensorFunctorCompIso`. The resulting `derivedTensorFunctorCompIsoOfBaseChange` assumes that the canonical triple-tensor comparison of Tag 0BZ4 is an isomorphism. It identifies the composite of derived tensoring with N and N′ with derived tensoring by `compTensorResolution N N′`, the ordinary relative tensor of the chosen bimodule resolutions, not necessarily the ordinary tensor of N and N′ themselves. The module docstring also lists the version with K-flatness of C over R as hypothesis (Tag 09S4); it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ5](https://stacks.math.columbia.edu/tag/0BZ5) | `derivedTensorFunctorCompIsoOfBaseChange` | the composite of the two derived tensor functors is the derived tensor functor of the composite bimodule, under the Tag 0BZ4 isomorphism that the source itself assumes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBaseChangeSecondVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfKFlatAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
