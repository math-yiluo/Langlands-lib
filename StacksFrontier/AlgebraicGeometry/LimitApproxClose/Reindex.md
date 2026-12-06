# Cofinal reindexing of inverse limits

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Reindex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_le_comp` proves that monotone maps with cofinal image compose to one: choose a dominating element in the intermediate preorder, then another upstairs, and use monotonicity. For a monotone γ : L → M with cofinal image, L nonempty and directed, `isLimitWhiskerOfCofinal` says that a limiting cone over a scheme diagram indexed by the order dual of M stays limiting after restriction along γ to the order dual of L. Cofinality makes the induced dual functor initial, and restriction along an initial functor preserves limiting cones. Both preorders and the schemes share one universe.

Separately, `locallyOfFiniteType_terminal_from_opens` shows that every open subscheme of a scheme locally of finite type over the terminal scheme is locally of finite type over it, by composition with the open immersion. It does not assert quasi-compactness for arbitrary opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Reindex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
