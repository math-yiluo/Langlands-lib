# Twisted inverse image along morphisms of affine schemes

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ClosedPointTwistedInverseImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map R → S, `twistedInverseImage_spec_isoDerivedHom` compares the right adjoint (Tag 0A9E; its existence is the instance `isLeftAdjoint_quasiCoherentDerivedPushforward_spec`) of quasi-coherent derived pushforward along Spec S → Spec R with derived Hom from S over R under derived sheafification. The comparison follows by identifying affine pushforward with restriction of scalars and taking the right adjoints. Applying it to the residue-field map of a local ring identifies twisted inverse image at its closed point with derived Hom from the residue field (`twistedInverseImage_residuePoint_isoDerivedHom`). This comparison does not impose Cohen–Macaulayness or evaluate the resulting complex for a dualizing module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ClosedPointTwistedInverseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
