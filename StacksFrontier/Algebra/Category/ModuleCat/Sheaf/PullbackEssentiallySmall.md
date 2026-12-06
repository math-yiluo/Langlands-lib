# Pullback of module presheaves from essential smallness

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackEssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be a functor with `C` essentially small and `D` locally small in universe `v`. Let `R` and `S` be presheaves of rings on `D` and `C` respectively, with ring and module sections in universe `v`. Given `φ : S ⟶ F.op ⋙ R`, `PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall` supplies a left adjoint to pushforward along `φ`.

For each object of `Dᵒᵖ`, the comma category used for pointwise left Kan extension along `F.op` is essentially small in `v`. The left Kan extension adjunction along `F.op` then makes restriction of presheaves of types along `F.op` a right adjoint. The proof lifts this adjunction through the free–forgetful adjunction for module presheaves, whose counit components are regular epimorphisms.

The module docstring also discusses the sheaf and independent ring-universe versions, which are not stated here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03D6](https://stacks.math.columbia.edu/tag/03D6) | `isRightAdjoint_pushforward_of_essentiallySmall` | part (2), presheaves of modules over an essentially small site |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackEssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall_univLE`, `SheafOfModules.presheafPushforward_isRightAdjoint_of_essentiallySmall`, `SheafOfModules.presheafPushforward_isRightAdjoint_of_essentiallySmall_univLE`, `SheafOfModules.pushforward_isRightAdjoint_of_essentiallySmall`, `SheafOfModules.pushforward_isRightAdjoint_of_essentiallySmall_univLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
