# Tensor pairing and invertibility of a negative twist

Module `StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given an isomorphism L ⊗ N ≃ 𝒪_X on a scheme, `tensorPairing_zero_right` says its pairing on sections over any open sends (a, 0) to zero, by linearity and vanishing of the pure tensor. If L and N are invertible, `isInvertible_tensorSheaf_tensorPowerModule_neg_one` gives invertibility of L ⊗ N⁻¹, since the negative tensor power of N is invertible and tensoring preserves invertibility. Neither statement computes degrees. The module docstring announces the degree identity for an invertible module with a nonzero section on a proper integral curve and parts (1) to (5) of Tag 0B40; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Curve/SectionDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 3 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
