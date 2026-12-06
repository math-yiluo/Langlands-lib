# Saturated multiplicative systems

Module `StacksFrontier.CategoryTheory.Localization.Saturated.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.MorphismProperty.IsSaturated W` is a structure asking that a morphism property W of a category have both a left and a right calculus of fractions, which together make it a multiplicative system, and satisfy `mem_of_comp_mem_comp`: for composable f, g, h, if `f ≫ g` and `g ≫ h` lie in W then g lies in W. `IsSaturated.isMultiplicative` extracts inclusion of identities and closure under composition from the left calculus. Mathlib's `IsMultiplicative` alone asks only for identities and composition, which is why the two calculi are bundled.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05Q8](https://stacks.math.columbia.edu/tag/05Q8) | `IsSaturated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/Saturated/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
