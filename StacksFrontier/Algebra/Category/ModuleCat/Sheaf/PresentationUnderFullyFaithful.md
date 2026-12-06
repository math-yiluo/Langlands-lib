# Preservation of finite presentations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PresentationUnderFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Φ be a functor between categories of module sheaves on two sites, with rings and modules in the same universe w. Assume abelian groups in that universe admit sheafification on both sites, and that the maps inverted by sheafification there are the locally bijective maps. Suppose Φ preserves colimits of size (w,w) and is equipped with an isomorphism from the target structure module to its value on the source structure module.

Then `Stacks.SheafOfModules.presentation_map_isFinite` says that mapping a finite presentation P along Φ with Mathlib's `SheafOfModules.Presentation.map` gives a finite presentation: the presentation map leaves both index types, for generators and relations, unchanged. Φ need not be fully faithful. The converse and the slice-restriction colimit statement announced in the module docstring are not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PresentationUnderFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.overMapIsoPushforwardId`, `Stacks.SheafOfModules.presentationOfMap`, `Stacks.SheafOfModules.presentationOfMap_generators_I`, `Stacks.SheafOfModules.presentationOfMap_isFinite`, `Stacks.SheafOfModules.presentationOfMap_relations_I`, `Stacks.SheafOfModules.preservesColimitsOfSize_overMap`, `Stacks.SheafOfModules.pushforwardOverMapIso_inv_eq_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
