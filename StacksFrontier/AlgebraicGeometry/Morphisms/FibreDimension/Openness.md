# Openness of bounded local fibre dimension

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isOpen_setOf_fiberDimensionAt_le` states that for f : X ⟶ S locally of finite type and n ∈ ℕ, the locus of x ∈ X where the fibre X_{f(x)} has local topological dimension at most n is open. The fibre point is `f.asFiber x`.

Local fibre dimension is unchanged on the open charts used to reduce to a map Spec T ⟶ Spec R induced by a ring map R → T. On this chart `affine_fiberDimensionAt_eq` identifies it with `Algebra.relativeDimensionAt` at the corresponding prime of T, and the openness follows from upper semicontinuity for finite type algebras.

The module docstring also announces retrocompactness of this locus under local finite presentation; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02FZ](https://stacks.math.columbia.edu/tag/02FZ) | `isOpen_setOf_fiberDimensionAt_le` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.1.3 | `isOpen_setOf_fiberDimensionAt_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/Openness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCompact_inter_affineChart`, `AlgebraicGeometry.isRetrocompact_setOf_fiberDimensionAt_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
