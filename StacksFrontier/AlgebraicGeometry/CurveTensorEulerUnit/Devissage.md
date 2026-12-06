# Dévissage of the tensor Euler formula on a proper curve

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Devissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper curve and a finite locally free sheaf `E` of rank `n`, the theorem `exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add` proves that `E ⊗ F` is coherent and `χ(E ⊗ F) = r·deg(E) + n·χ(F)` for a coherent sheaf `F`, where `r` is the fibre rank of `F` at the generic point. It assumes finite-dimensional cohomology for all coherent sheaves, a coherent-module dévissage principle, and the tensor Euler formula `χ(E ⊗ G) = n·χ(G)` for coherent `G` with support of dimension at most zero.

Four auxiliary results are proved: `fiberRank_unit_eq_one` (the structure sheaf has fibre rank one everywhere), `fiberRank_eq_zero_of_notMem_supp` (the fibre rank vanishes off the support), `notMem_of_isClosed_of_ne_univ` (the generic point of an irreducible quasi-sober space lies in no proper closed subset) and `topologicalKrullDim_le_zero_of_isClosed_of_ne_univ` (a proper closed subset of an irreducible space of dimension at most one has dimension at most zero).

Tensoring with `E`, which is flat, preserves short exact sequences, and `eulerCharacteristic_tensorSheaf_add_of_shortExact_of_finiteDimensional` gives additivity of `χ(E ⊗ −)` given the finiteness hypothesis. Together with additivity of `χ` and of the generic fibre rank, this makes the formula a two-out-of-three property. The structure-sheaf case uses its rank one and the degree formula. A sheaf supported in a proper closed subset has rank zero at the generic point and support of dimension at most zero, so that case is the supplied zero-dimensional formula.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 6.0 | `fiberRank_unit_eq_one` | Clause (iii) for schemes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Devissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
