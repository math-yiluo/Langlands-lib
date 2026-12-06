# Direct-sum formula before sheafifying extension by zero

Module `StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a category `C` with morphisms in universe `u` (its objects may lie in any universe), an object `U` and a presheaf of rings `S : Cᵒᵖ ⥤ RingCat.{u}`, `directSumPresheaf` takes a presheaf of modules `G` on `C/U` to the presheaf of `S`-modules with value `⨁_{φ : V ⟶ U} G(V →φ U)` over `V`. Restriction along `g : W ⟶ V` sends the summand indexed by `φ` into the summand indexed by `g ≫ φ` by the restriction map of `G` (`presheafRestriction_ι_apply`); restrictions are semilinear over the maps of `S`.

Assuming that restriction of presheaves of modules along `Over.forget U` has a left adjoint, `directSumPresheafIso` identifies this presheaf with the presheaf-level pullback of `G`, the value of that left adjoint. The inclusion of the summands is a map from `G` to the restriction of the direct sum (`directSumInclusion`), maps out of the direct sum are induced summandwise by maps from `G` to a restriction (`directSumDesc`), and the two comparisons are built from the unit and the adjoint transpose. For `C : Type u` the left adjoint exists by Mathlib (`presheafRestrictionIsRightAdjoint`). Then, for a sheaf of rings `R` and a sheaf of `R.over U`-modules `G`, `extensionByZeroPresheafSectionIso` gives the direct-sum formula for the sections over each `V` of the presheaf-level pullback, **before sheafification**. Its inverse on the `φ`-summand is the `φ`-component of the unit of the presheaf adjunction (`extensionByZeroPresheafSectionIso_inv_ι`, stated with `HEq`).

Most rows of the tables below are attached to Mathlib's sheaf-level `SheafOfModules.pullback`, `SheafOfModules.pullbackPushforwardAdjunction` and `SheafOfModules.pullbackIso`, which the file does not use.

Reference: Stacks Tag [03DI](https://stacks.math.columbia.edu/tag/03DI).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DI](https://stacks.math.columbia.edu/tag/03DI) | `extensionByZeroPresheafSectionIso` | direct-sum formula |
| [03DI](https://stacks.math.columbia.edu/tag/03DI) | `extensionByZeroPresheafSectionIso_inv_ι` | canonical direct-sum comparison |
| [03DI](https://stacks.math.columbia.edu/tag/03DI) | `SheafOfModules.pullback` | extension-by-zero functor |
| [03DI](https://stacks.math.columbia.edu/tag/03DI) | `SheafOfModules.pullbackPushforwardAdjunction` | adjunction |
| [03DI](https://stacks.math.columbia.edu/tag/03DI) | `SheafOfModules.pullbackIso` | sheafification |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.6.1 | `SheafOfModules.pullback` | more general |
| SGA | 3 III 0.1.4 | `SheafOfModules.pullback` | more general |
| SGA | 4 VI 8.7.1 | `SheafOfModules.pullback` | partial |
| SGA | 4 XVII 4.1 | `SheafOfModules.pullback` |  |
| SGA | 7 XIV 4.5 | `SheafOfModules.pullback` | more general |
| EGA | IV 11.9.16 | `SheafOfModules.pullback` | more general |
| EGA | IV 2.5.1 | `SheafOfModules.pullback` | partial |
| EGA | IV 4.8.2 | `SheafOfModules.pullback` | more general |
| EGA | IV 9.4.9 | `SheafOfModules.pullback` |  |
| SGA | 3 VIIA 1.3 | `SheafOfModules.pullbackPushforwardAdjunction` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sites.ExtensionByZero.directSumPresheaf_map`, `Stacks.Sites.ExtensionByZero.directSumPresheaf_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
