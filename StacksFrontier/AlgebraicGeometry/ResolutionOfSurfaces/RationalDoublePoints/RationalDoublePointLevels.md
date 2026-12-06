# The four levels of a rational double point

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.RationalDoublePointLevels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`rationalDoublePointLevel n R x` defines the levels: a good coordinate at 0, the first generator of a double-line relation with the unit condition at 1, the second generator of a double-line relation at 2, and any maximal-ideal element in case II at 3. There are no higher levels, and an element at a level lies in the maximal ideal (`mem_maximalIdeal_of_rationalDoublePointLevel`). The levels survive local maps surjective on residue fields and carrying the maximal ideal onto the maximal ideal (`rationalDoublePointLevel_map`), in particular ring isomorphisms (`rationalDoublePointLevel_ringEquiv`) and maximal-ideal completion of a Noetherian local ring (`rationalDoublePointLevel_adicCompletion`).

For a rational double point situation, `RationalDoublePointSituation.exists_chartData` identifies the local ring at a singular point of the blowup lying in the chart attached to b with the localization of A[𝔪/b] at a maximal ideal over 𝔪, compatibly with the maps from A, and records that this localization is a Noetherian normal domain of dimension two that is not regular. `map_maximalIdeal_eq_span_of_chart` and `surjective_residue_of_chart` transport principal exceptional ideals and surjectivity on residue fields from the chart localization to the stalk; `exists_situation_level` turns a level at a ring isomorphic to such a stalk into a level at a rational double point situation. In case I, either the blowup has no singular points or the ring has an element at level 0 (`singularLocus_eq_empty_or_level_zero`); `descent_of_isCaseOne` applies this at a case I singular point. `exists_rationalDoublePointLevel`: for any rational double point situation, either the blowup has no singular points or the ring carries an element at some level.

The module docstring lists the descent `RationalDoublePointSituation.step_rationalDoublePointLevel` among its results; it is proved in `RationalDoublePointLevelStep`, not here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/RationalDoublePointLevels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalDoublePointSituation.step_level_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
