# A quasi-affine stage in the spectrum of a fibre product ring

Module `StacksFrontier.AlgebraicGeometry.LimitApproxJoin.StepTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let τ be a cocone from the global sections of the stages of a scheme diagram D to a ring R, and s : B ⟶ R a ring map. Take a quasi-affine stage `D.obj j`, finitely many elements g l of B, and global sections f l of the stage with τ (f l) = s (g l). Suppose the map of localizations of B and R away from each g l is bijective, and the basic opens of the f l are affine and cover the stage. `AlgebraicGeometry.isOpenImmersion_toSpecΓ_comp_SpecMap_snd` proves that `D.obj j` → Spec Γ(D.obj j, ⊤) → Spec (B ×_R Γ(D.obj j, ⊤)), the second map induced by the projection to the stage ring, is an open immersion. The ring criterion embeds the union of the D(f l), which is the image of the stage.

`isOpenImmersion_toSpecΓ_comp_SpecMap_snd_of_basicOpen_le` supplies the localization hypothesis when s is restriction along an open immersion V ⟶ Y with V quasi-compact, Y quasi-compact quasi-separated, and each basic open of g l inside the image.

The file cites Stacks Project Tags 07RN, 01P7 and 01Z9.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxJoin/StepTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
