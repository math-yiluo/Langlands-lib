# Exactness and reflection of exactness for extension by zero

Module `StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)` with `C : Type u`, `Category.{u} C` and rings in `RingCat.{u}`, with weak abelian sheafification whose inverted maps are the locally bijective ones, and let `U` be an object of `C`. `sheafRestrictionIsRightAdjoint` makes restriction of sheaves of modules along `Over.forget U` a right adjoint, so its left adjoint, extension by zero, is Mathlib's `SheafOfModules.pullback` for the identity of `R.over U`. `extensionByZero_exact` proves that this functor is exact. It preserves monomorphisms (`extensionByZero_preservesMonomorphisms`): before sheafification, the direct-sum formula for the sections over `V`, natural in the module (`extensionByZeroSectionMap_naturality`), identifies the map at `V` with the coproduct over the arrows `V ⟶ U` of the component monomorphisms, a monomorphism by AB4 for modules (`mono_sigmaMap`, `extensionByZeroSummandsMap_mono`); sheafification preserves monomorphisms. As a left adjoint it also preserves cokernels, which gives exactness and `instPreservesFiniteLimitsExtensionByZero`.

`extensionByZero_exact_iff` shows that a short complex of sheaves of modules on `C/U` is exact if and only if its extension by zero is. The unit of the adjunction is a monomorphism: before sheafification it is the inclusion of the summand indexed by the structure arrow `V ⟶ U`; the sheafification unit is locally injective, local injectivity survives restriction to the slice, and a locally injective map out of a sheaf is injective. A monic unit makes the left adjoint faithful, and an exact faithful functor reflects exactness.

The module docstring also announces a compatibility of extension by zero with the forgetful functors to abelian sheaves and a computation of a left Kan extension along the slice projection; these are not in the file.

References: Stacks Tags [03DJ](https://stacks.math.columbia.edu/tag/03DJ) and [0E8G](https://stacks.math.columbia.edu/tag/0E8G).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DJ](https://stacks.math.columbia.edu/tag/03DJ) | `extensionByZero_exact` |  |
| [0E8G](https://stacks.math.columbia.edu/tag/0E8G) | `extensionByZero_exact_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sites.ExtensionByZero.extensionByZeroCompToSheafIso`, `Stacks.Sites.ExtensionByZero.isIso_lanSigmaDesc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
