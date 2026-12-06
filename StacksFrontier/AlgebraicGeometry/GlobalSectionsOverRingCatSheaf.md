# Global sections as modules over the base ring

Module `StacksFrontier.AlgebraicGeometry.GlobalSectionsOverRingCatSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f from a scheme X to Spec A, `secsOver f` is the functor taking a sheaf of 𝒪_X-modules to its global sections, with A acting through A ≅ Γ(Spec A, 𝒪) → Γ(X, 𝒪_X). It is `globalSectionsOver f` with its source written `SheafOfModules X.ringCatSheaf` instead of `X.Modules`, and `secsOver_additive` records that it is additive. This is the ordinary global-sections functor, not a derived functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlobalSectionsOverRingCatSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
