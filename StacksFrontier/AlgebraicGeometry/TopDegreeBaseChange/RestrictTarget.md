# Preserving higher-direct-image vanishing on a target restriction

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.RestrictTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a top-degree base-change situation, let V be a quasi-compact open of the target. The open inclusion of its preimage is quasi-compact (`quasiCompact_preimage_ι`). By `vanishes_above_morphismRestrict`, the higher direct images along the restriction f ∣_ V of every quasi-coherent module on f⁻¹(V) vanish in every degree above the situation's degree d.

For the proof, a quasi-coherent module on the preimage extends to a quasi-coherent module on the full source (Tag 01PE), and the higher direct images of the extension vanish above d by the situation's hypothesis. Restricting this zero object to V and applying the higher-direct-image comparison for open restriction gives vanishing for the original module along the restricted morphism. This is the localization step in Tag 0EX3, not the verification of its hypotheses after arbitrary base change.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/RestrictTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
