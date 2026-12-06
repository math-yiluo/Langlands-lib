# Monoidal pullback of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → Y` of ringed spaces, `pullbackMonoidal` makes the module pullback `f^*` a strong monoidal functor for the localized monoidal structure `Stacks.SheafOfModules.monoidalCategory` on each side, restated over `Stacks.RingedSpace.structureRingSheaf` as `monoidalCategory`. The composite of presheaf pullback and sheafification is monoidal; `liftingIso` identifies it with sheafification followed by sheaf pullback. Since sheafification is localization at local isomorphisms, the monoidal structure descends. The instance `isInvertible_pullbackFunctor_obj` deduces that the pullback of an invertible module is invertible. No flatness of f is required.

The module docstring also lists two results that identify the tensorator of `pullbackMonoidal` with one assembled from the presheaf-level comparison of Tag 01CD; they are not in the file, which states nothing about that tensorator.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.4 | `sheafifyFunctor` | A-module structure on aM |
| EGA | 0 4.3.4 | `pullbackMonoidal` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidalSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 11 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.PullbackMonoidalSheaf.presheafPullback_mu_comp`, `Stacks.PullbackMonoidalSheaf.pullbackMonoidal_mu`, `Stacks.PullbackMonoidalSheaf.sheafifyUnitIso`, `Stacks.PullbackMonoidalSheaf.structureSheaf_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
