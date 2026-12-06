# The categorical Mittag-Leffler condition

Module `StacksFrontier.CategoryTheory.Abelian.InverseSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse system `F : ℕᵒᵖ ⥤ C` in an abelian category and `i ≤ k`, `transitionImage F i k h` is the image of the transition map `F(k) ⟶ F(i)`, as a subobject of `F(i)`. `IsMittagLefflerCategorical F` asks that for each `i` there is a `c ≥ i` such that the image from `F(k)` equals the image from `F(c)` for every `k ≥ c`. The stabilization is at each fixed target index, and the bound may depend on it.

The module docstring also announces that inverse systems in an additive (abelian) category form an additive (abelian) category, and that the condition is preserved by exact functors and natural isomorphisms; none of this is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02N0](https://stacks.math.columbia.edu/tag/02N0) | `IsMittagLefflerCategorical` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 13.1.2 | `IsMittagLefflerCategorical` | ℕ-indexed systems |
| EGA | III 4.1.7 | `IsMittagLefflerCategorical` |  |
| SGA | 4½ Rapport 4.11 | `IsMittagLefflerCategorical` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/InverseSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
