# Euler characteristic from a finite direct-sum isomorphism

Module `StacksFrontier.AlgebraicGeometry.TensorEulerZeroDim.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be proper over a field `k`, `G` coherent, and `E` a module sheaf on `X`. If the sheaf tensor `E ⊗ G` is isomorphic to `G^{⊞ n}`, `exists_eulerCharacteristic_tensorSheaf_eq_mul_of_iso_biprodPow` gives coherence of `E ⊗ G` and `χ(X, E ⊗ G) = n · χ(X, G)`. It transports coherence and Euler characteristic along the given isomorphism and uses additivity for the finite biproduct. The isomorphism is a hypothesis; the result itself imposes neither a support dimension on `G` nor a local freeness condition on `E`. The module docstring also announces the case of an invertible or rank-one locally free `E`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorEulerZeroDim/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank_one`, `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
