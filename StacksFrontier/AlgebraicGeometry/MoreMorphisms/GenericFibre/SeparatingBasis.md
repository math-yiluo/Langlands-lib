# Separating transcendence bases and a primitive generator

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.SeparatingBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L/K be an essentially finite-type field extension with L geometrically reduced over K. `separablyGenerated_of_isGeometricallyReduced` gives a separating transcendence basis by the geometric reducedness criterion for separable generation: for a prime exponential characteristic it uses the linear independence criterion for powers, in characteristic zero the perfectness of K. If the transcendence degree is the natural number r, `exists_primitive_separating_transcendence_basis` gives x₀, …, x_r such that the first r form a transcendence basis, all r + 1 generate L/K as a field, and x_r is separable over K(x₀, …, x_{r−1}). The finite separable extension of the rational function field admits a primitive element. `exists_trdeg_primitive_separating_transcendence_basis` also supplies the natural number r, using finite generation to make the transcendence degree finite. Separable generation is the finitely generated case of Tag 030W; the primitive element comes from Tag 030Q, in Steps B and C of Tag 0559.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 5.6 | `exists_finite_separating_transcendence_basis` | (iv)⇒(i), K a field |
| SGA | 1 II 5.6 | `separablyGenerated_of_isGeometricallyReduced` | (iv) ⇒ (i) for fields |
| SGA | 1 II 5.6 | `exists_primitive_separating_transcendence_basis` | (iv) ⇒ (i) for fields |
| SGA | 1 II 5.6 | `exists_trdeg_primitive_separating_transcendence_basis` | (iv) ⇒ (i) for fields |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/SeparatingBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
