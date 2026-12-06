# The tensor Euler formula with the zero-dimensional case supplied

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.RankN`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_devissage_rank` concerns a proper curve, a finite locally free sheaf `E` of arbitrary constant rank `n`, and a coherent sheaf `F`. It gives that `E ⊗ F` is coherent and `χ(E ⊗ F) = r·deg(E) + n·χ(F)`, where `r` is the fibre rank of `F` at the generic point.

It applies `exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_devissage` and supplies its zero-dimensional hypothesis by `exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank`: tensoring with `E` a coherent sheaf whose support has dimension at most zero multiplies its Euler characteristic by `n`. The dévissage principle and finite-dimensional cohomology of the structure sheaf and coherent sheaves supported in proper closed subsets remain hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/RankN.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
