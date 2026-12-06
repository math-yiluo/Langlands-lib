# The cone over stages glued from two opens

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StepThreeCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U₁, U₂ be opens of a scheme S with U₁ ⊔ U₂ = ⊤. Let Dx, Dy, Dw be diagrams of schemes, α : Dw ⟶ Dx and β : Dw ⟶ Dy natural transformations with open-immersion components, and pX, pY, pW cones with vertices U₁, U₂ and U₁ ⊓ U₂ such that the inclusions of U₁ ⊓ U₂ followed by pX and pY are pW followed by α and β.

`gluePairOpensDescApp` is the map at one stage from the gluing of U₁ and U₂ along their intersection to the gluing of Dx j and Dy j along Dw j, given on the two pieces by the cone legs followed by the two legs of the target (`gluePairInl_gluePairOpensDescApp`, `gluePairInr_gluePairOpensDescApp`); `gluePairOpensDescApp_naturality` checks naturality on the two pieces. `gluePairFunctorCone` composes these maps with the inverse of the isomorphism between S and the gluing of U₁ and U₂, giving a cone with vertex S over the stagewise gluing `gluePairFunctor α β`. `ι_gluePairFunctorCone_app_left` and `ι_gluePairFunctorCone_app_right` say that its restrictions to U₁ and U₂ are pX and pY followed by the two legs.

`preimage_opensRange_gluePairFunctorCone_left` says that the image of the first leg of each glued stage pulls back along the cone to U₁, assuming that the image of β pulls back along pY to the overlap inside U₂; `preimage_opensRange_gluePairFunctorCone_right` is the symmetric statement, assuming it of α and pX. The proofs work on the gluing of U₁ and U₂, where points of the two pieces over the intersection are identified, and transfer the equality to S by `opens_eq_of_iso_preimage_eq`. The file builds the cone without asserting its limiting property; the index category may lie in any universes.

The file cites Stacks Project Tags 07RN (this is the cone of step (iii) of its one-affine-open step), 01JA and 01YT.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepThreeCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
