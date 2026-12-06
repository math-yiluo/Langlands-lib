# Binary biproducts: pairings and copairings

Module `StacksCore.CategoryTheory.Limits.Shapes.BinaryBiproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with zero morphisms, let `X ⊞ Y` be a binary biproduct. The lemma `CategoryTheory.Limits.biprod.comp_lift` gives `f ≫ biprod.lift g h = biprod.lift (f ≫ g) (f ≫ h)` for maps of the indicated types. Dually, `CategoryTheory.Limits.biprod.desc_comp` gives `biprod.desc f g ≫ h = biprod.desc (f ≫ h) (g ≫ h)`.

The proofs check the components against the two projections or inclusions. Both formulas are simp lemmas and have reassociated variants, which are not simp lemmas. The module docstring also announces two lemmas composing `biprod.lift` with `biprod.map` and `biprod.map` with `biprod.desc`, and Stacks attributions; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0101](https://stacks.math.columbia.edu/tag/0101) | `CategoryTheory.Limits.biprodIso` |  |
| [0102](https://stacks.math.columbia.edu/tag/0102) | `CategoryTheory.Limits.biprod` |  |
| [0102](https://stacks.math.columbia.edu/tag/0102) | `CategoryTheory.Limits.biprod.inl_fst` |  |
| [0102](https://stacks.math.columbia.edu/tag/0102) | `CategoryTheory.Limits.biprod.inl_snd` |  |
| [0102](https://stacks.math.columbia.edu/tag/0102) | `CategoryTheory.Limits.biprod.inr_snd` |  |
| [0102](https://stacks.math.columbia.edu/tag/0102) | `CategoryTheory.Limits.biprod.inr_fst` |  |
| [09QG](https://stacks.math.columbia.edu/tag/09QG) | `CategoryTheory.Limits.kernelBiprodFstIso` |  |
| [09QG](https://stacks.math.columbia.edu/tag/09QG) | `CategoryTheory.Limits.cokernelBiproductιIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Limits/Shapes/BinaryBiproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Limits.biprod.lift_map`, `CategoryTheory.Limits.biprod.lift_map_assoc`, `CategoryTheory.Limits.biprod.map_desc`, `CategoryTheory.Limits.biprod.map_desc_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
