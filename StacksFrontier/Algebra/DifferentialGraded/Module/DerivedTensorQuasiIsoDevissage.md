# Derived tensor inverts quasi-isomorphisms of bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorQuasiIsoDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring, all in one universe. If f : N → N′ is a map of DG (A, B)-bimodules and a quasi-isomorphism on their underlying right DG B-modules, then 1 ⊗ᴸ_A f is an isomorphism of functors D(A) ⥤ D(B): `DifferentialGraded.Bimodule.quasiIsoInvertsDerivedTensor` proves the statement `QuasiIsoInvertsDerivedTensor A B`.

It follows by the dévissage `property_of_coproducts_of_two_out_of_three_of_shifts` (Tag 0FQE) from three clauses. At each shift A[k] of the regular right module, left orthogonality to acyclics makes the comparison with ordinary tensor invertible. The unit isomorphism `tensorShiftRegularIsoComp` A[k] ⊗_A N ≅ N[k] is natural in N (`tensorShiftRegularIsoComp_naturality`) and so identifies ordinary 1 ⊗ f at A[k] with f[k]. Hence ordinary 1 ⊗ f at A[k] is a quasi-isomorphism (`quasiIso_tensorModuleNatTrans_app_shift_regularModule`) and 1 ⊗ᴸ f is invertible at A[k] (`isIso_derivedTensorNatTrans_app_shift_regularModule`). For coproducts indexed in the same universe, both functors preserve them by the derived tensor–Hom adjunction (`isIso_derivedTensorNatTrans_app_sigma`). For distinguished triangles, shift compatibility turns the transformation into a triangle morphism, and two invertible components force the third: `derivedTensorTwoOutOfThree` proves the property `DerivedTensorTwoOutOfThree A B`, and `quasiIsoInvertsDerivedTensor_of_twoOutOfThree` derives the main result from it. The triangle and coproduct checks themselves do not require f to be a quasi-isomorphism. The module docstring also describes consequences for Tag 09S4 with a K-flat hypothesis; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09S3](https://stacks.math.columbia.edu/tag/09S3) | `isIso_derivedTensorNatTrans_app_shift_regularModule` | the second assertion at the shifts A[k] of the algebra, where the quasi-isomorphism hypothesis enters |
| [09S3](https://stacks.math.columbia.edu/tag/09S3) | `isIso_derivedTensorNatTrans_app_sigma` | the second assertion at a direct sum, from the summands |
| [09S3](https://stacks.math.columbia.edu/tag/09S3) | `derivedTensorTwoOutOfThree` | the second assertion along a distinguished triangle, two out of three |
| [09S3](https://stacks.math.columbia.edu/tag/09S3) | `quasiIsoInvertsDerivedTensor` | the second assertion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorQuasiIsoDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfKFlat'`, `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfKFlatOfTwoOutOfThree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
