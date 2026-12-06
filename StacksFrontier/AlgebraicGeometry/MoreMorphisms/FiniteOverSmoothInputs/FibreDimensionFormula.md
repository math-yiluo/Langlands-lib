# Dimension at a point of a locally finite-type fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmoothInputs.FibreDimensionFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finite-type morphism and a point x of the source, the local topological dimension of its fibre at the corresponding fibre point equals the Krull dimension of the fibre local ring plus the transcendence degree of the residue field at x over that of its image. The formula, `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg`, compares in `WithBot ℕ∞` through `Cardinal.toENat`; its proof applies the dimension formula over the residue field of the base point, with the residue field at x identified with that of the corresponding fibre point.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02FX](https://stacks.math.columbia.edu/tag/02FX) | `topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.8 | `topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg` | more general |
| SGA | 1 II 5.8 | `topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg` | n = p + trdeg_k κ(x) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmoothInputs/FibreDimensionFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
