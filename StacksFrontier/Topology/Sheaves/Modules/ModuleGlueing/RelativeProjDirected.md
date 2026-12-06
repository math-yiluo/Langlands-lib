# Transition data for twisting sheaves of a relative Proj from directed data

Module `StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjDirected`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a relative Proj situation, with charts `relativeProjChart s W` of `relativeProj s` over the affine opens W of the base. Comparisons between the twisting sheaves O(n) of two charts are naturally available only along an inclusion W ≤ W' of affine opens, while the gluing of the twisting sheaves needs a `TwistTransition`, comparing any two charts. The file closes this gap with the descent of locally directed gluing data.

- `opensRange_relativeProjChart_mono`: W ≤ W' implies that the image of the chart over W lies in that over W'.
- `locallyDirected_relativeProjChart`: the overlap of the images of the charts over W and W' is covered by the images of the charts over the affine opens contained in W ∩ W', because the affine opens form a basis of the base.
- `DirectedTwistTransition s n`: for each inclusion W ≤ W' and each open V of `relativeProj s` inside the image of the chart over W, an O(V)-linear isomorphism between the sections over V of the pushforwards of the two chart twists, commuting with restriction and functorial in the inclusion.
- `DirectedTwistTransition.toModulesDirectedGlueData`: the chart twists with such data, as a `ModulesDirectedGlueData` on `relativeProj s`, the two lemmas above giving its topological conditions.
- `DirectedTwistTransition.toTwistTransition`: the pairwise transition data obtained by descent, the comparison of two charts over V being glued from the comparisons through the charts over affine opens inside W ∩ W'.
- `toTwistTransition_trans_eq_trans_symm`: for W ≤ W' and V inside the chart over W, the resulting comparison from the chart over W' to that over W is the inverse of the given comparison for W ≤ W'.

## Watch for

The directed data is a hypothesis; the file constructs none, and it does not prove Tag 01NR, as its docstring says. The module docstring also announces the twisting sheaf glued from directed data and a statement on the comparison through a smaller affine open in general; the file holds only the passage to `TwistTransition` and the special case above. Everything lies in one universe u.

The file cites Tags 01NR, 01NO, 01NQ and 00AM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjDirected.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.DirectedTwistTransition.toTwistTransition_trans_eq`, `Stacks.RelativeProj.Situation.DirectedTwistTransition.twist`, `Stacks.RelativeProj.Situation.DirectedTwistTransition.twistChartIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
