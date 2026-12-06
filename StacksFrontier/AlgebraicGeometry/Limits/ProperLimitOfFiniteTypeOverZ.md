# Approximation of a proper map by proper maps of finite type over the integers

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperLimitOfFiniteTypeOverZ`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper morphism `f : X → S` with S quasi-compact and quasi-separated, `exists_isLimit_isProper_finiteType_arrow` gives a limit arrow isomorphic to f in the arrow category of a directed inverse system of proper morphisms with targets of finite type over `Spec ℤ`. Both source and target transition maps are affine.

The proof approximates the base by Noetherian schemes of finite type, forms stage-image systems for f and the identity of the base, and descends the map between them. The lemma `eventually_isProper_morphismAt`, Tag 0CNV for an index in the scheme universe over a quasi-compact quasi-separated limit, gives properness on a tail; it takes the closed-immersion factorisation of f from `exists_isClosedImmersion_isProper_finitePresentation`. `GoodDiagram.finiteType_terminalFrom_image` shows that the stages of an image system are of finite type over `ℤ` when the base stages are, and `isCofilteredOrEmpty_opposite_of_isDirected` and `initial_overMap_of_isDirected` are order-theoretic auxiliaries. Finally `exists_isDirectedOrder_initial` reindexes that tail by the opposite of a directed preorder without changing its limit. The construction gives a system of models, not a claim that a single stage recovers the original morphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A0P](https://stacks.math.columbia.edu/tag/0A0P) | `exists_isLimit_isProper_finiteType_arrow` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperLimitOfFiniteTypeOverZ.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitNoetherianSituation.eventually_isProper_morphismAt'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
