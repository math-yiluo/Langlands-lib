# Sections of direct sums on a quasi-compact open

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a topological space `X` and `U` a quasi-compact open. For any index type `I`, `Stacks.SheafOfModules.preservesCoproducts_evaluation_of_isCompact` states that evaluation of `R`-module sheaves at `U` preserves colimits of shape `Discrete I`. Thus, for a coproduct of a family `Fᵢ`, the canonical comparison from `⨁ᵢ Fᵢ(U)` to `(⨁ᵢ Fᵢ)(U)` is an isomorphism.

The lemma `isQuasiCompactObject_of_isCompact` shows that a quasi-compact open is a quasi-compact object of the site of opens: a covering family of it has a finite subfamily that still covers, obtained from a finite open subcover. The proof then uses the site-theoretic coproduct theorem for sections in abelian groups and transfers it to module-valued evaluation by lifting universes and reflecting colimits. The index universe need not equal the section universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01AI](https://stacks.math.columbia.edu/tag/01AI) | `preservesCoproducts_evaluation_of_isCompact` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VI 1.6.1 | `isQuasiCompactObject_of_isCompact` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasiCompactCoproductSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
