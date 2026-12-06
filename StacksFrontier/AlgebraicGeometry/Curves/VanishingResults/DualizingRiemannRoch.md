# Counting sections of a zero-dimensional quotient

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingRiemannRoch`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Cohen–Macaulay curve situation, let `0 → A → B → Q → 0` be an exact sequence of coherent sheaves, with support of `Q` of dimension at most zero. The theorem `finrank_cohomologyOverField_zero_eq_eulerCharacteristic_sub` gives `dim H⁰(X,Q) = χ(B)−χ(A)`, expressed in the integers.

The quotient has no positive-degree cohomology. In degree one this is the bound by the dimension of its support, and in higher degrees it follows from the curve's dimension. The private `eulerCharacteristic_eq_sub_finrank` writes the Euler characteristic of a coherent module on the curve as `h⁰ − h¹`, so that of `Q` is the dimension of its global sections, and Euler characteristic is additive in the short exact sequence. The module docstring also announces `dim_k H¹(X, ω) = 1` and `χ(𝒪_X) = −χ(ω)` for a dualizing sheaf `ω` with its duality isomorphisms supplied; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingRiemannRoch.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.eulerCharacteristic_unit_eq_neg_eulerCharacteristic_of_unitDual`, `AlgebraicGeometry.CohenMacaulayCurveSituation.finrank_cohomologyOverField_one_eq_one_of_unitDual`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
