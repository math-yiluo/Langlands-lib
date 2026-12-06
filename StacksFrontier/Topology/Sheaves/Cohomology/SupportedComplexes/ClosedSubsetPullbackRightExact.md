# Right exactness of the pullback of sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPullbackRightExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces, with the spaces, rings and sections in one universe, and f^* the pullback of sheaves of modules, `RingedSpaceModuleAdjunction.modulePullback f`.

- `RingedSpaceModuleAdjunction.preservesColimits_modulePullback`: f^* preserves all colimits, being left adjoint to f_* (`modulePullbackPushforwardAdjunction f`).
- `RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback`: f^* preserves finite colimits, that is, it is right exact.

The module docstring also announces that f^* is an exact functor as soon as it preserves finite limits, in general and for the inclusion of a closed subset; these statements are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.6 | `preservesColimits_modulePullback` | ringed spaces, u* |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPullbackRightExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.exactFunctor_modulePullback_of_preservesFiniteLimits`, `Stacks.Cohomology.SupportedComplexes.pullbackExact_of_preservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
