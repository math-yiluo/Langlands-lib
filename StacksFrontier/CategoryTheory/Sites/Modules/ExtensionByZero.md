# Extension by zero from a slice site

Module `StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `O` on `(C, J)` and an object `U` of `C`, `extensionByZero` sends sheaves of `O.over U`-modules on `C/U` to sheaves of `O`-modules, with module universe `max u v m` (`u`, `v` the site universes). `extensionByZeroAdjunction` makes it left adjoint to restriction `overFunctor O U`.

At the presheaf level, `pushforwardIdIso` identifies pushforward along `Over.forget U` with the identity ring map with `pushforward₀`, and the library's right adjointness of `pushforward₀` (Stacks 03EJ) is transported along it (`pushforwardId_isRightAdjoint`, `presheafOverRestriction`). The sheaf-level restriction is then a right adjoint by Mathlib's pullback construction, pulling back as presheaves and sheafifying (`sheafOverRestriction`); `extensionByZero` is that pullback. This uses weak abelian sheafification and the identification of the inverted maps with the locally bijective maps. The ring universe is independent of the site and module universes. The module docstring also lists a separate right-adjointness instance for `overFunctor O U`, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 VI 1.4 | `extensionByZero` | Z open |
| SGA | 4 IV 11.3.1 | `extensionByZero` |  |
| SGA | 4 IV 11.3.3 | `extensionByZero` | partial |
| SGA | 4 IV 14.2 | `extensionByZeroAdjunction` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafOfModules.extensionByZero_isLeftAdjoint`, `SheafOfModules.overFunctor_isRightAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
