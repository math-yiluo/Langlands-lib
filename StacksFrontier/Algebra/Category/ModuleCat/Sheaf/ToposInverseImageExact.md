# Finite limits and inverse image of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposInverseImageExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of topoi f : Sh(C,J) → Sh(D,K) and a sheaf of rings O on (D,K), `Stacks.Sheaves.RingedToposModules.inverseImageModules_preservesFiniteLimits` proves left exactness of inverse image from O-modules to f⁻¹O-modules. It uses sheaf composition for forgetting additive groups to sets on both sites and for forgetting rings to sets on the target.

`CategoryTheory.Sheaf.sheafComposeForgetAb_preservesFiniteLimits` reduces the finite-limit assertion for the additive-sheaf forgetful functor to pointwise limits of presheaves. This gives `moduleSheafFunctor_preservesFiniteLimits` for the underlying set sheaf of a module. The comparison with f⁻¹ on underlying sheaves of sets then gives the result by reflection of limits. This is the left-exactness half of Tag 04JC for sheaves of modules. The module docstring also announces right exactness and the preservation of short exact sequences; they are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.7 | `inverseImageModules_preservesFiniteLimits` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposInverseImageExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RingedToposModules.inverseImageModules_isLeftAdjoint`, `Stacks.Sheaves.RingedToposModules.inverseImageModules_preservesFiniteColimits`, `Stacks.Sheaves.RingedToposModules.inverseImageModules_preservesFiniteColimits_inst`, `Stacks.Sheaves.RingedToposModules.inverseImageModules_preservesFiniteLimits_inst`, `Stacks.Sheaves.RingedToposModules.shortExact_map_inverseImageModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
