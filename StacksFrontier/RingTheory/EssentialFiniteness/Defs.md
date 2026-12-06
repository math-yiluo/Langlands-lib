# Ring maps essentially of finite type

Module `StacksFrontier.RingTheory.EssentialFiniteness.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsEssentiallyOfFiniteType R S f` holds when the target of `f : R → S` is a localization of a finite type `R`-algebra `T` at some submonoid of `T`. The algebra structures form a scalar tower so that `R → T → S` agrees with the given map. The rings `R`, `S` and `T` all lie in one universe `u`.

The module docstring also announces a predicate for ring maps essentially of finite presentation; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00QM](https://stacks.math.columbia.edu/tag/00QM) | `IsEssentiallyOfFiniteType` | (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.3.8 | `IsEssentiallyOfFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/EssentialFiniteness/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `IsEssentiallyOfFinitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
