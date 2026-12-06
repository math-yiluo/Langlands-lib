# Gluing relative Proj over affine base charts

Module `StacksFrontier.AlgebraicGeometry.RelativeProjGlue.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded localization at a degree-zero element s, `isOpenImmersion_projMap` identifies the induced map on Proj as an open immersion under the irrelevant-ideal hypothesis. On each homogeneous chart the ring map is localization at the image of s. In particular, for f on an affine base open U, the transition morphism of `D(f) ⊆ U` is an open immersion (`isOpenImmersion_resMap`), and `opensRange_resMap` identifies the image of restriction to D(f) with the inverse image of D(f) under the structure map of the Proj chart.

On the affine Zariski site with principal-open transitions, `isPullback_transition` gives the Cartesian transition squares. The charts form a functor `chartFunctor` on that site, and the resulting `relativeGluingData` glues the affine-base Proj schemes to `relativeProj` with its structure map. The identity `isPullback_chart` identifies each chart with the inverse image of its base open; `transition_comp_chart` says that a transition followed by the chart of the larger open is the chart of the smaller. These results use that every arrow of the site is a principal-open inclusion `D(f) ⊆ V`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.1 | `isOpenImmersion_resMap` | ρ_{U', special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjGlue/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
