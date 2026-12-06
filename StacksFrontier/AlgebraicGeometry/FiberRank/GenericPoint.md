# Fibre rank at the generic point of an integral scheme

Module `StacksFrontier.AlgebraicGeometry.FiberRank.GenericPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an integral scheme X the local ring at the generic point is the function field, so the stalk of every module there is free (`free_stalk_genericPoint`). For a module of finite type, `fiberRank_genericPoint_eq_finrank_stalk` identifies its fibre rank at the generic point with the dimension of the stalk over that field. For a short exact sequence of coherent modules, `fiberRank_genericPoint_add_of_shortExact` shows that these generic ranks are additive: the stalk sequence is short exact (the imported `stalkShortExact`), the stalks are finite-dimensional, and dimension over a field is additive along short exact sequences (`finrank_eq_add_of_exact`, through `Module.length`). No Noetherian hypothesis is needed.

The finiteness of the stalks of a coherent module at every point, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 6.0 | `finrank_eq_add_of_exact` | (ii), special case |
| SGA | 6 I 6.0 | `fiberRank_genericPoint_add_of_shortExact` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/GenericPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
