# Tensoring with finite rank on zero-dimensional support

Module `StacksFrontier.AlgebraicGeometry.TensorEulerZeroDim.FiniteRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally Noetherian scheme `X`, a coherent `G` with support of topological Krull dimension at most zero, and a finite locally free module `E` of rank `n`, `nonempty_tensorSheafIso_biprodPow_of_topologicalKrullDim_supp_le_zero` gives `E ⊗ G ≅ G^{⊞ n}`. Choose neighborhoods meeting the support in one point, with local sections of `E` giving a basis of its stalk there. Maps defined by elementary tensors glue because overlaps between different such neighborhoods avoid the support. Off the support both stalks vanish; on the support `bijective_sum_stalkMapL_of_germ_basis` proves bijectivity from the tensor-stalk formula and the finite-basis tensor equivalence (`bijective_sum_tmul_right`). The resulting isomorphism depends on choices of local bases.

With `X` proper over a field, `exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank` gives coherence and `χ(X, E ⊗ G) = n · χ(X, G)` by transporting to that finite direct sum. Properness over the field supplies the locally Noetherian hypothesis for the isomorphism. The module docstring also announces the same formula with the coherent factor written first, as the declaration carrying Tag 0AYT; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorEulerZeroDim/FiniteRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_rank_mul`, `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_unit_eq_mul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
