# Evaluation and conditional coevaluation of derived duals

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DualityPairing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`derivedStructureSheafGlobalSectionsEquiv` identifies \(H^0(R\Gamma(Z))\) with maps from \(\mathcal O[0]\) to \(Z\), by comparing \(R\mathcal H(\mathcal O,Z)\) with \(Z\). `derivedIdentitySection` is the map \(\mathcal O\to R\mathcal H(K,K)\) corresponding to \(\mathrm{id}_K\).

`derivedDualEvaluation` is \(K^\vee\otimes^{\mathbf L}K\to\mathcal O\), the transpose of \(\mathrm{id}_{K^\vee}\), for any \(K\). If the specified comparison \(K\otimes^{\mathbf L}K^\vee\to R\mathcal H(K,K)\) is invertible, `derivedDualCoevaluation` composes the identity section with its inverse. `derivedDualCoevaluation_comp` recovers the identity section after composing with that comparison. No invertibility of the comparison or triangle identities are asserted here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FPU](https://stacks.math.columbia.edu/tag/0FPU) | `derivedDualEvaluation` | evaluation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/DualityPairing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
