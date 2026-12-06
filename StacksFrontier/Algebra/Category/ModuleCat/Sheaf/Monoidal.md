# Monoidal structures on sheaves of modules by localization

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (C,J) be a site with weak sheafification of abelian groups, with locally bijective maps precisely the maps inverted by that sheafification. The ring and module universes agree but need not dominate either site universe. The localization constructions also use the sheaf-composition condition for the forgetful functor from commutative rings to rings.

`Stacks.SheafOfModules.localIso` pulls back the abelian presheaf class J.W along the underlying-presheaf functor. This class is stable under right whiskering by the imported tensor result and under left whiskering by `localIso_whiskerLeft`, which moves the right-hand result across the braiding. These give `isMonoidal_localIso`.

For a commutative ring sheaf R, `SheafOfModules.stacksMonoidalCategory` and `SheafOfModules.stacksSymmetricCategory` give the localized structures on modules over `Tensor.ringSheaf R`, and `SheafOfModules.sheafification_monoidal` supplies monoidality of module sheafification. The category also has a zero object (`Stacks.SheafOfModules.Tensor.hasZeroObject`). The module docstring lists these structures under their names in the source library, together with a separate braided structure for this ring sheaf that the file does not have; the braiding here is part of `stacksSymmetricCategory`.

For a commutative ring presheaf 𝒪 with a sheaf proof for the underlying ring presheaf, `sheafifyFunctor` is the localization at `localIso`. The reflective counit gives `sheafifyValIso` and its instance at the structure module gives `sheafifyUnitIso`. In this presentation `Stacks.SheafOfModules.monoidalCategory` and `Stacks.SheafOfModules.braidedCategory` are obtained by localization. The tensor comparison `sheafifyTensorIso` identifies P♯ ⊗ Q♯ with (P ⊗ Q)♯; `tensorObjIso` combines it with the counit to compare the localized tensor with the sheafified objectwise tensor on module sheaves.

The structure definitions are not global instances. The module docstring also announces a symmetric structure and a separate tensor-unit equality in the second presentation; neither declaration is supplied here.

References: [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) and [Tag 05NA](https://stacks.math.columbia.edu/tag/05NA).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.4 | `sheafifyFunctor` | A-module structure on aM |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Monoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `SheafOfModules.braidedCategory`, `Stacks.SheafOfModules.symmetricCategory`, `Stacks.SheafOfModules.tensorUnit_eq`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `SheafOfModules.monoidalCategory` is `SheafOfModules.stacksMonoidalCategory` here; `SheafOfModules.symmetricCategory` is `SheafOfModules.stacksSymmetricCategory` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
