# Pushforwards of injective modules are acyclic for sections

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.PushforwardOfAnInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces (`RingedSpace.{u, u}`), with f_* the module pushforward `RingedSpaceModuleAdjunction.modulePushforward f`, and let I be an injective sheaf of 𝒪_X-modules. `modulePushforward_underlying_isFlasque` proves that the underlying sheaf of abelian groups of f_*I is flasque: the sections of f_*I over V are those of I over f⁻¹V, and the restriction maps of I are surjective by `InjectiveRestriction.injective_restriction_surjective`. `pushforward_injective_rightAcyclic` deduces with `rightAcyclic_evaluation_of_isFlasque` that f_*I is right acyclic (`stacksRightAcyclic`) for the sections functor `SheafOfModules.evaluation` on every open V of Y. The derived categories are `HasDerivedCategory.standard`, and the right derived functor exists because sheaves of modules have enough injectives. The local instance `sheafOfModules_abelian` records the abelian structure.

The module docstring also announces the vanishing of the positive Čech cohomology of f_*I (part (1) of Tag 01EX), which the file does not contain.

`pushforward_injective_rightAcyclic` is part (2) of Tag 01EX.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EX](https://stacks.math.columbia.edu/tag/01EX) | `pushforward_injective_rightAcyclic` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.7 | `modulePushforward_underlying_isFlasque` | partial |
| EGA | 0 12.2.4 | `modulePushforward_underlying_isFlasque` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/PushforwardOfAnInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.PushforwardAcyclic.pushforward_injective_cechCohomology_isZero_of_flasqueCechVanishing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
