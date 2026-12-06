# Directed index of charted subalgebras

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StageCharted`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram F of commutative rings on a preorder K and families r k : Fin n → F k, one of fixed length n at each stage, assume that each localization F k[1/r k l] is of finite type over ℤ. Consider the pairs (k, A) with A ⊆ F k a ℤ-subalgebra charted by r k in the sense of `IsChartedSubalgebra`. `Stacks.StageSubalgebra.nonempty_isChartedSubalgebra` gives a pair if K is nonempty; `Stacks.StageSubalgebra.exists_le_proj_isChartedSubalgebra` proves cofinality of the projection to K; `Stacks.StageSubalgebra.isDirected_isChartedSubalgebra` gives directedness when K is directed. The proofs feed the general results on such pairs with two facts: charted subalgebras are finitely generated, and there is one above any finitely generated subalgebra at each stage (`exists_isChartedSubalgebra_ge`, applied to the bottom subalgebra for existence). No compatibility of the charting families across stages is assumed. The stages and rings share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageCharted.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
