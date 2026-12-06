# An open immersion into the spectrum of a ring fibre product

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFinish.StageOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B → R and Rᵢ → R be ring maps, let g l ∈ B be finitely many elements, and let f l ∈ Rᵢ map to the images of the g l. Suppose B localized at g l maps isomorphically to R localized at the image of g l, for all l. `AlgebraicGeometry.isOpenImmersion_spec_fibreProduct_of_app_eq` proves that the union of the D(f l) in Spec Rᵢ maps by an open immersion to Spec(B ×_R Rᵢ) via the second projection. The proof applies the general localization criterion for a cartesian square of rings, `isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback` (Stacks Project Tag 01Z9), to the fibre-product ring square. No colimit or filteredness assumption is needed once the lifts are supplied. The choice of a stage at which such lifts exist and their transport to later stages, announced in the module docstring, are not in this file. The file also cites Stacks Project Tags 07RN and 01P7.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFinish/StageOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.app_eq_of_app_eq_map`, `AlgebraicGeometry.exists_stage_isOpenImmersion_spec_fibreProduct`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
