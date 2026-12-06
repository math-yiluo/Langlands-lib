# The symmetric sheaf tensor product with specified coherence maps

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings on (C,J) whose underlying ring presheaf is a sheaf. Rings and modules share a universe. Assume weak sheafification of abelian groups and that its inverted maps are precisely the locally bijective maps.

`Stacks.SheafOfModules.sheafTensorStruct` uses the sheafified objectwise tensor on objects and the structure module as unit. It uses the explicitly defined tensor associator and unitors from the tensor-power construction. The maps `sheafifyTensorHom`, `sheafifyWhiskerLeft` and `sheafifyWhiskerRight` are the sheafifications of the respective presheaf maps.

The comparison `tensorObjIso` from the localized tensor is natural in both factors (`tensorObjIso_naturality`). The associator and unitor comparisons identify the fixed maps with the corresponding conjugates of the localized constraints. The associator comparison uses the formulas for the monoidal structure with the sheaf tensor as its tensor object; the unitor comparisons use the monoidal functor laws of sheafification. `tensorObjIso_braiding` uses `sheafifyBraided` to compare the fixed symmetry map with the localized braiding.

The faithful identity functor `toSheafLocalized` has as target the type synonym `SheafLocalizedMonoidal`, which carries the localized structure. The comparison isomorphisms supply `sheafTensorInducingData` for this functor, so `sheafTensorMonoidal` is the structure induced along it (`Monoidal.induced`). Braiding and symmetry follow by faithfulness, giving `sheafTensorSymmetric` with the specified tensor-product braiding. These are chosen structures, not global instances. The module docstring also mentions a monoidal-functor structure on sheafification beside `sheafifyBraided`; it is not in this file.

References: [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU) and [Tag 05NA](https://stacks.math.columbia.edu/tag/05NA).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalInduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 22 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.sheafifyMonoidal`, `Stacks.SheafOfModules.sheafifyValIso_inv_sheafify`, `Stacks.SheafOfModules.toSheafifyVal_naturality`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
