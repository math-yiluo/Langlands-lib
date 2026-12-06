# The rank of a module sheaf at a fibre

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEuler.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `fiberRank F x` is the dimension over the residue field `κ(x)` of the fibre `κ(x) ⊗_{𝒪_{X,x}} F_x`, for an arbitrary module sheaf `F` on a scheme `X`. It is the natural-valued `Module.finrank`, which is zero for an infinite-dimensional fibre. The module docstring also announces that the Euler characteristic does not depend on the coherence proof supplied to it; that result is not in this file, and neither is the Euler-characteristic formula of Tag 0AYV that the docstring discusses.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 7.5 | `fiberRank` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEuler/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CurveTensorEuler.eulerCharacteristic_irrelevant`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
