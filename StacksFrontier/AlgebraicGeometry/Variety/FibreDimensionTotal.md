# Bounding dimension using only closed points

Module `StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Jacobson space T, a bound d on the local dimension at every closed point bounds `dim T` (`TopologicalSpace.topologicalKrullDim_le_of_isClosed_singleton`). Pick a closed point of the smallest member of a chain of irreducible closed sets. Every open neighbourhood of that point retains a chain of the same length, so the local dimension bounds its length.

Let `f : X → Y` be over a field k, with `X, Y` locally of finite type over k. If `dim_x(X_{f(x)}) + dim_{f(x)}(Y) ≤ d` for every closed `x ∈ X`, then `dim X ≤ d` (`AlgebraicGeometry.topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target`). Apply the pointwise fibre-and-target inequality and then the Jacobson-space bound, X being Jacobson as it is locally of finite type over a field. The hypothesis bounds the sum, not each term separately.

The module docstring also announces the bound dim X ≤ d + e from separate bounds on all local fibre dimensions and on dim Y, with its strict and whole-fibre variants; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.6.1 | `topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target` | (iii), special case |
| EGA | IV 5.6.7 | `topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target` | special case |
| SGA | 6 X 3.3 | `topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/FibreDimensionTotal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le`, `AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt`, `AlgebraicGeometry.topologicalKrullDim_le_add_of_topologicalKrullDimAt_fiber_le`, `AlgebraicGeometry.topologicalKrullDim_lt_of_topologicalKrullDimAt_fiber_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
