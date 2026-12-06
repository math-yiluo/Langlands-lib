# Independence of the open chosen to define a regular immersion

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isRegularImmersion_iff_of_open`: for an immersion i : Z → X that factors as a closed immersion j into an open U of X (j ≫ U.ι = i), i is a regular immersion if and only if the defining ideal sheaf of j on U is regular. The proof compares U with the canonical open `i.coborderRange`: U lies inside it, and j followed by the inclusion is the canonical closed factor (`closedFactor_comp_resLE_eq_liftCoborder`). Then `isRegularIdealSheaf_comp_open_iff` applies: for a closed immersion j and an open immersion f with j ≫ f closed, the defining ideal of j ≫ f is regular if and only if that of j is. Its affine computations transport weakly regular generators along flat restriction maps (`isWeaklyRegular_map_of_flat`, `isWeaklyRegular_ofFn_map_of_flat`) and use the support of the quotient to decide where regularity must be checked. The tagged theorem is the independence-of-open part of Tag 063J part (1).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `isRegularImmersion_iff_of_open` | part (1): independence of the chosen open |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 16.9.2 | `isRegularIdealSheaf_comp_open_iff` | independence of U |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/RegularOpenIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
