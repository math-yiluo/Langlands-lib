# Excellent stalks over a complete local ring

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStepCompletedStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme locally of finite type over the spectrum of an excellent ring, its stalks are excellent, since they are essentially of finite type over localizations of that ring (`isExcellent_stalk_of_locallyOfFiniteType_of_isExcellent`). A Noetherian local ring precomplete for its maximal ideal is excellent, so over such a base the stalks are excellent (`isExcellent_stalk_of_locallyOfFiniteType_of_isPrecomplete`) and Nagata in the library's sense `StacksIsNagataRing` (`isNagataRing_stalk_of_locallyOfFiniteType_of_isPrecomplete`).

The maximal-ideal completion of an excellent normal local ring is a normal domain (`isNormalDomain_adicCompletion_of_isExcellent`): excellence makes the completion map regular, normality ascends along it, and the resulting ring is local. `isNormalDomain_adicCompletion_stalk_of_locallyOfFiniteType` applies this to normal stalks over the precomplete Noetherian base.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.8.3 | `isExcellent_stalk_of_locallyOfFiniteType_of_isExcellent` | (ii), special case |
| EGA | IV 7.8.3 | `isExcellent_stalk_of_locallyOfFiniteType_of_isPrecomplete` | more general |
| EGA | IV 2.3.9 | `isNormalDomain_adicCompletion_of_isExcellent` | special case |
| EGA | IV 7.8.3 | `isNormalDomain_adicCompletion_of_isExcellent` | (v), special case |
| SGA | 4 XV 3.4 | `isNormalDomain_adicCompletion_stalk_of_locallyOfFiniteType` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteCaseStepCompletedStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
