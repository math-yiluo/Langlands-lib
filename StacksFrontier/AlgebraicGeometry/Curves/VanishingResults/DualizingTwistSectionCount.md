# Counting sections of the quotient by a dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingTwistSectionCount`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible `ℒ`, `isoDualSheafTensorPowerModuleNegOne` identifies `ℒ` with the dual of its inverse, `ℒ ≅ (ℒ^{⊗−1})^∨` (last clause of Tag 0B8K), and `tensorSheafDualSheafTensorPowerModuleNegOneIso` gives `(ℒ^{⊗−1})^∨ ⊗ ℳ ≅ ℳ ⊗ ℒ`. On a proper `k`-scheme `X` of dimension at most one with dualizing sheaf `ω_X = H^{−1}(f^×𝒪_{Spec k})`, `finrank_cohomologyOverField_zero_tensorSheaf_dualizing_eq_one_tensorPowerModule` proves `dim_k H⁰(X, ω_X ⊗ ℒ) = dim_k H¹(X, ℒ^{⊗−1})`, the duality of dimensions of Tag 0BS6 (3) read at `ℒ^{⊗−1}`. In the same setting, without an `IsCurve` hypothesis, `invertibleCurveDegree_tensorPowerModule_neg_one_of_topologicalKrullDim_le_one` gives `deg(ℒ^{⊗−1}) = −deg(ℒ)`, and `finrank_cohomologyOverField_zero_eq_zero_of_subsingleton_sections` says `H⁰(X, ℳ)` has dimension zero when `ℳ` has no nonzero global section.

In Situation Tag 0B5D, with `ω_X` coherent, `H⁰(X, ℒ^{⊗−1}) = 0` and `H¹(X, ω_X ⊗ ℒ) = 0`, `eulerCharacteristic_tensorSheaf_dualizing_sub_eq_invertibleCurveDegree` proves `χ(X, ω_X ⊗ ℒ) − χ(X, ω_X) = deg(ℒ)`. Both Euler characteristics reduce to `h⁰ − h¹` (Tag 02UZ); the duality above gives `χ(X, ω_X ⊗ ℒ) = −χ(X, ℒ^{⊗−1})`; the degree of an invertible module is its Euler characteristic minus `χ(X, 𝒪_X)`; and `χ(X, ω_X) = −χ(X, 𝒪_X)`.

Under the same hypotheses, `finrank_cohomologyOverField_zero_eq_invertibleCurveDegree` proves `dim_k H⁰(X, 𝒬) = deg(ℒ)` for a short exact sequence `0 → ω_X → ω_X ⊗ ℒ → 𝒬 → 0` of coherent modules with `𝒬` supported in dimension at most zero; its terms are given as modules on `X` with equations identifying the first two. The same count for the cokernel of a monomorphism `ω_X → ω_X ⊗ ℒ`, which the module docstring lists, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VIII 3.5 | `isoDualSheafTensorPowerModuleNegOne` | Sheaf-level clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwistSectionCount.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.finrank_cohomologyOverField_zero_cokernel_eq_invertibleCurveDegree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
