# Graded objects

Module `StacksCore.CategoryTheory.GradedObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a category with finite coproducts, `X : GradedObject I C` an `I`-graded family, and `p : I → J`. If each fiber of `p` contains only finitely many `i` for which `X i` is not a zero object, `CategoryTheory.GradedObject.hasMap_of_finite` gives `X.HasMap p`: the coproduct of the family over each fiber exists. The proof applies the finite-support coproduct criterion to each fiber. Neither the fibers nor the grading sets themselves need to be finite.

The module docstring relates this to the existence remark after Tag 012Z; the category of graded objects and the shifts it also discusses (Tags 0125, 09MG) are Mathlib constructions, not definitions of this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0125](https://stacks.math.columbia.edu/tag/0125) | `CategoryTheory.GradedObject` | for an arbitrary index type and an arbitrary category |
| [0125](https://stacks.math.columbia.edu/tag/0125) | `CategoryTheory.GradedObject.categoryOfGradedObjects` | the category structure |
| [09MG](https://stacks.math.columbia.edu/tag/09MG) | `CategoryTheory.GradedObject.hasShift` | for translation by any `s` in an `AddCommGroup` grading; the tag is `s := 1` |
| [09MG](https://stacks.math.columbia.edu/tag/09MG) | `CategoryTheory.GradedObject.shiftFunctor_obj_apply` | the computation rule: at `s := 1` it is the tag's `A[k]^i = A^{k + i}` |
| [09MG](https://stacks.math.columbia.edu/tag/09MG) | `CategoryTheory.GradedObject.shiftFunctor_map_apply` | the shift on morphisms |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/GradedObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
