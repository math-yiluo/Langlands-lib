# Fibre comparison for an elementary étale neighbourhood

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.FibreComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S, a : T → S and t ∈ T, `AlgebraicGeometry.ConnectedComponentSection.baseChangeFiberMap_isPullback` exhibits the fibre at t of X ×_S T → T as the base change of X_{a(t)} along Spec κ(t) → Spec κ(a(t)), using the cartesian square defining the base change. For an elementary étale neighborhood (U,u) of s, the residue-field map is invertible, so `elementaryFiberIso` identifies the new fibre at u with X_s, composing the base-change comparison with transport along the equality of base points (`fiberIsoOfEq_hom_fiberToSpecResidueField`). The lemmas `elementaryFiberIso_hom_fiberι` and `elementaryFiberIso_hom_fiberToSpecResidueField` give compatibility with the inclusion in the total space and with the morphisms to the spectra of the residue fields. This supplies the fibre comparison used in Tag 055W.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/FibreComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
