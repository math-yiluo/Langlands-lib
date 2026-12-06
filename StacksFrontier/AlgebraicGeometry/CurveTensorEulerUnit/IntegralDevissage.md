# The tensor Euler formula using integral dévissage

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.IntegralDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a proper curve over a field, let `E` be finite locally free of rank `n` and let `F` be coherent. The theorem `exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_h02O6` obtains that `E ⊗ F` is coherent and `χ(E ⊗ F) = r·deg(E) + n·χ(F)`, with `r` the generic fibre rank of `F`.

The remaining explicit hypotheses are finite-dimensional cohomology in every degree for the structure sheaf and for each coherent sheaf supported in a proper closed subset. Properness gives Noetherianity, and the dévissage theorem for coherent modules on an integral Noetherian scheme supplies the principle for passing from those test sheaves to all coherent sheaves. Thus dévissage is no longer a hypothesis, but the specified cohomology finiteness still is.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/IntegralDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
