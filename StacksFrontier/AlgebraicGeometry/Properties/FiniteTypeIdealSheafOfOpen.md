# A finite-type ideal for the complement of a quasi-compact open

Module `StacksFrontier.AlgebraicGeometry.Properties.FiniteTypeIdealSheafOfOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be quasi-compact and quasi-separated. If a quasi-coherent ideal sheaf is the unit ideal on a finite family of affine opens, `exists_isFiniteType_forall_ideal_eq_top` finds a finite-type quasi-coherent ideal subsheaf that is still the unit ideal on every member. It chooses a finite-type ideal subsheaf containing the unit on each open, then takes their finite sum.

`exists_isFiniteType_support_eq_compl` applies this to the vanishing ideal of the closed complement of a quasi-compact open, using a finite affine cover of the open. The resulting ideal vanishes on the closed complement, and its vanishing locus misses every member of that cover, so its support is exactly the complement of the open: the implication (2) ⟹ (4) of Tag 01PH.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/FiniteTypeIdealSheafOfOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
