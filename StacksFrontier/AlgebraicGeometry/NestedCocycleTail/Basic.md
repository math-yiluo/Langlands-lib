# Evaluating the nested projective twist comparison on sections

Module `StacksFrontier.AlgebraicGeometry.NestedCocycleTail.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`chartLeg` takes an open immersion and an isomorphism from the restricted module sheaf to another sheaf on its source. It sends a section over a larger open to a section on the source open by restricting to its image and then evaluating the sheaf isomorphism.

For nested affine opens in the base of a relative projective spectrum, `pushNested_app_val` computes the pushed-forward twist comparison by this formula, using the proved action of its tail isomorphism. `cmpNested_app_val` reads the same formula for the local comparison when the open of the projective scheme lies over the smaller base open.

`IsEvalComposite` is the pointwise statement that two supplied functions compose to a third. If these three functions compute three local module isomorphisms on a given open, `isComposite_of_eval` transfers the pointwise identity to the local isomorphisms. This lemma requires the function-level identity and does not establish a chart cocycle. The module docstring also announces a chart-level cocycle and the reduction of the nested cocycle to it; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NestedCocycleTail/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.NestedCocycleTail.IsChartCocycle`, `Stacks.AlgebraicGeometry.NestedCocycleTail.isNestedCocycle_of_isChartCocycle`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
