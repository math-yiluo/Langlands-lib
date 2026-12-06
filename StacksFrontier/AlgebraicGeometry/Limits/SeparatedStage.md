# Eventual separatedness over a base

Module `StacksFrontier.AlgebraicGeometry.Limits.SeparatedStage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be quasi-separated and let a directed inverse system of quasi-compact quasi-separated schemes with affine transitions carry compatible maps to S. If the induced map from the limit to S is separated, `AlgebraicGeometry.eventually_isSeparated_of_isLimit` gives an index after which every stage map to S is separated. The directed preorder is nonempty and essentially small relative to the scheme universe. The proof applies `eventually_isSeparated_app` to the bundled `DescentSituation` built from these data, with its base index chosen from `Nonempty I`, after rewriting each composite from the limit to S as the given separated map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/SeparatedStage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
