# Transitive restriction of modules and sections to slice sites

Module `StacksFrontier.AlgebraicGeometry.RingedSpace.RestrictTransitive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `f : U′ ⟶ U` of objects of a site, the slice comparison `overFunctorMap` identifies restriction to `U` followed by transfer to `U′` with direct restriction to `U′`. Conjugating by that comparison defines `overRestrict f` on morphisms `M.over U ⟶ N.over U` between restricted sheaves of modules. It commutes with composition (`overRestrict_comp`) and agrees with direct restriction when the morphism comes from the original site (`overRestrict_map`, by naturality of the comparison).

A section of `M` over `U` restricts to a global section of the slice restriction `M.over U′` (`overSectionsAlong`). The file identifies the restricted unit module with the slice unit (`overUnitIso`) and uses the correspondence between sections and maps from the unit (`unitSection`, `overUnitHom`). `overRestrict_eq_overUnitHom` says that restricting a map out of the unit along `f` gives the map classified by the restricted section; `overUnitHom_comp` says that if `p : M ⟶ N` sends a section `a` over `V` to the restriction of `s` along `f₂ : V ⟶ U`, then for `f₁ : U′ ⟶ V` the map classified by the restriction of `a`, followed by the restriction of `p`, is the map classified by the restriction of `s` along `f₁ ≫ f₂`. Instances supply finite biproducts on the slice (`hasFiniteBiproducts_over`) and finite-limit preservation of slice restriction for opens of a topological space with no further hypotheses (`overFunctor_preservesFiniteLimits_opens`). The module docstring also announces additivity lemmas for `overRestrict`; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 1.3 | `overFunctor_preservesFiniteLimits_opens` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RingedSpace/RestrictTransitive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `SheafOfModules.overRestrict_add`, `SheafOfModules.overRestrict_sub`, `SheafOfModules.overRestrict_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
