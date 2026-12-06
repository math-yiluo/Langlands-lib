# Gluing an open union along its intersection

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.OpenCoverGlue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For opens U₁, U₂ of a scheme S, `Scheme.gluePairOpensHom` maps their gluing along U₁ ⊓ U₂ to S; it restricts to the two open inclusions on the two pieces. Points of different pieces with equal image lie over a point of U₁ ⊓ U₂ and are already identified in the gluing (`Scheme.gluePairInl_eq_gluePairInr_of_val_eq`), so the map is injective (`Scheme.injective_gluePairOpensHom`). The two pieces cover the gluing, so injectivity and the two open inclusions make it an open immersion (`Scheme.isOpenImmersion_gluePairOpensHom`), with image U₁ ⊔ U₂ (`Scheme.opensRange_gluePairOpensHom`). `Scheme.preimage_gluePairOpensHom_left` and `Scheme.preimage_gluePairOpensHom_right` identify the inverse images of U₁ and U₂ with the images of the two pieces. When U₁ ⊔ U₂ = ⊤, `Scheme.gluePairOpensIso` is an isomorphism from the gluing to S whose forward map is the canonical one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/OpenCoverGlue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
