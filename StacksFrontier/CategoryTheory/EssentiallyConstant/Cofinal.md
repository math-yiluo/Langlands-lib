# Refining cospans along a final functor

Module `StacksFrontier.CategoryTheory.EssentiallyConstant.Cofinal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `H : I ⥤ J` be a final functor between filtered categories.

- `coc`: for `d` in `J` and arrows `k₁ : d ⟶ H c₁`, `k₂ : d ⟶ H c₂`, there are `c` in `I` and `p₁ : c₁ ⟶ c`, `p₂ : c₂ ⟶ c` with `k₁ ≫ H.map p₁ = k₂ ≫ H.map p₂`. The proof uses a common upper bound in `StructuredArrow d H`, filtered since `H` is final.
- `exists_lift_cospan`: for `t : i₀ ⟶ H i₀'`, `uJ : H j ⟶ kJ` and `vJ : i₀ ⟶ kJ`, there are `c` in `I`, `u : j ⟶ c`, `v : i₀' ⟶ c` and `z : kJ ⟶ H c` with `H.map u = uJ ≫ z` and `t ≫ H.map v = vJ ≫ z`. It is proved by applying `coc` twice.

The module docstring announces that essential constancy of a diagram is unchanged under restriction along a final functor (Tag 0A1S); that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 8.1.6 | `coc` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EssentiallyConstant/Cofinal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `essentiallyConstant_comp_final_of`, `essentiallyConstant_iff_comp_final`, `essentiallyConstant_of_comp_final`, `welldef`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
