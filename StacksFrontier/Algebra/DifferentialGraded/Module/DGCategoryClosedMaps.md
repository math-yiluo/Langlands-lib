# Closed homogeneous maps and null-homotopies after shifting

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DGCategoryClosedMaps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules L,M over a DG algebra A with commutative base, `DifferentialGradedModule.homogeneousMapDifferential_eq_zero_iff_exists_hom_shift` identifies a closed homogeneous map f of degree n with a DG module map L → M[n] having exactly the same underlying linear map. The sign (−1)ⁿ on the shifted differential turns closedness into the chain-map equation.

Given such a map F into the shift, `homotopic_zero_iff_exists_homogeneousMapDifferential` identifies F being null-homotopic with f being the differential of a homogeneous map of degree n−1, with equality on the underlying linear maps. The conversion between that map and a degree −1 homotopy into M[n] multiplies by (−1)ⁿ. No quotient-level identification is defined here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homogeneousMapDifferential_eq_zero_iff_exists_hom_shift` | closed_maps |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homotopic_zero_iff_exists_homogeneousMapDifferential` | boundaries_homotopies |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DGCategoryClosedMaps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
