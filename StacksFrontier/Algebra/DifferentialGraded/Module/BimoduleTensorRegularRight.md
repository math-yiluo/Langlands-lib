# Restriction of scalars as tensoring with the right regular DG bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorRegularRight`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a morphism ψ : C ⟶ B of DG algebras over a commutative ring R, `DifferentialGraded.Bimodule.regularRight ψ` is the DG (B, C)-bimodule B with the regular left action and right action through ψ. For a right DG B-module M, `tensorRegularRightIso` identifies M ⊗_B B with M restricted along ψ, sending x ⊗ b to xb (`tensorRegularRightIso_hom_pure`).

The forward map is the lift of the balanced pairing (x,b) ↦ xb, checked against grading, the right C-action and the signed differential. Its inverse sends x to x ⊗ 1. The tensor balance relation and d(1)=0 give the required identities; checking the naturality square on pure tensors gives `tensorRegularRightNatIso` on DG module functors.

## Homotopy and derived categories

The natural isomorphism descends through the homotopy quotient as `tensorHomotopyRegularRightIso`. Because restriction does not alter the underlying cochain complex of base-ring modules, `tensorPreservesQuasiIso_regularRight` shows that tensoring with `regularRight ψ` preserves quasi-isomorphisms. Its comparison with derived tensor is therefore invertible after localization, yielding `derivedTensorRegularRightIso` with derived restriction of scalars. This is the tensor half of Stacks 0BYX.

The algebras B and C and the modules are taken in the single universe of R (`DifferentialGradedAlgebra.{u, u} R`, `DifferentialGradedModule.{u, u, u}`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `tensorRegularRightNatIso` | restriction of scalars is tensoring with the regular bimodule, on differential graded modules |
| [0BYX](https://stacks.math.columbia.edu/tag/0BYX) | `derivedTensorRegularRightIso` | restriction of scalars is tensoring with the regular bimodule, on derived categories |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorRegularRight.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.regularRight_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
