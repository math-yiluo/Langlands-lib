# Total tensor complexes of associated sheaves

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineDerivedTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and cochain complexes M, K of R-modules, `affineTensorComplexIso` identifies the associated sheaf of their ordinary total tensor complex with the ordinary total tensor complex of their associated sheaves on Spec R. The isomorphism applies the affine tensor comparison (M ⊗_R N)~ ≅ M̃ ⊗ Ñ of Tag 01I8 on each summand Mⁱ ⊗_R Kʲ and commutes with the inclusions of the summands into degree i + j. Totalization uses direct sums; the differential comparison follows from naturality for the two differentials and additivity for the signs. The summand equation is part of the result, as a subtype. The file compares ordinary complexes only; the derived comparison M̃ ⊗^L K̃ ≅ (M ⊗^L_R K)~ that the module docstring announces is not in it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DX](https://stacks.math.columbia.edu/tag/08DX) | `affineTensorComplexIso` | part (2): the totalised ordinary comparison |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDerivedTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.StandardDerivedModuleCat.hasDerivedCategory`, `AlgebraicGeometry.affineDerivedTensorIso`, `AlgebraicGeometry.affineDerivedTensorIsoOfKFlat`, `AlgebraicGeometry.kFlatRep`, `AlgebraicGeometry.tildeDS`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
