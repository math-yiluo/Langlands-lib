# Reducing the tensor Euler formula to cohomology on the test sheaves

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.BaseCases`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a proper curve, let `E` be finite locally free of rank `n`, and let `F` be coherent. The theorem `exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_devissage` proves that `E ⊗ F` is coherent and
`χ(E ⊗ F) = r·deg(E) + n·χ(F)`,
where `r` is the fibre rank of `F` at the generic point.

It assumes a dévissage principle for properties satisfying two-out-of-three in coherent short exact sequences, with the structure sheaf and sheaves supported in proper closed subsets as the test cases. It also assumes finite-dimensional cohomology in every degree for those coherent test sheaves, and the tensor Euler formula `χ(E ⊗ G) = n·χ(G)`, with coherence of `E ⊗ G`, when the support of `G` has dimension at most zero. Dévissage extends the finiteness hypothesis to every coherent sheaf, enabling the general tensor Euler calculation. Neither the dévissage principle nor the zero-dimensional formula is supplied by this theorem. The rank-one version announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/BaseCases.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_devissage_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
