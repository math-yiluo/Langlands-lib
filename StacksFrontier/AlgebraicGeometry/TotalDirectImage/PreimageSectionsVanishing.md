# Uniform vanishing on inverse images of a target basis

Module `StacksFrontier.AlgebraicGeometry.TotalDirectImage.PreimageSectionsVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_isBasis_isZero_rightDerivedPlus_sectionsOnPreimage`: let f : X → S be quasi-compact and quasi-separated, with S quasi-compact. There is a basis of opens V of S and one natural number N such that the right-derived sections on f⁻¹(V) of every quasi-coherent module vanish in all integer degrees p ≥ N. The proof restates the imported bound `exists_isBasis_isZero_cohomology_preimage` for the integer-indexed derived functors `rightDerivedPlus`. It does not assert vanishing on inverse images of arbitrary opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TotalDirectImage/PreimageSectionsVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
