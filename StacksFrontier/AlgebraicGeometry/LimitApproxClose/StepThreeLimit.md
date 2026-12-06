# When the cone over glued stages is limiting

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StepThreeLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLimitCompatibleOpensConeOfIso` treats a natural transformation ν : E ⟶ D with open-immersion components whose images V j are compatible by inverse image, a cone c over D and an open U of its vertex to which every leg pulls V j back. Given a limiting cone p with vertex U over E whose legs followed by ν are the inclusion of U followed by the legs of c, it makes the restricted cone with vertex U over the subdiagram cut out by V limiting, by transport along `compatibleOpensDiagramIso`.

`isLimitGluePairFunctorCone` uses the setting of `gluePairFunctorCone`: opens U₁, U₂ of S with U₁ ⊔ U₂ = ⊤, natural transformations α : Dw ⟶ Dx and β : Dw ⟶ Dy with open-immersion components over a cofiltered index, and compatible cones pX, pY, pW with vertices U₁, U₂ and U₁ ⊓ U₂. It assumes that the images of α and of β are compatible by inverse image, that the image of α pulls back along pX to the overlap inside U₁ and that of β along pY to the overlap inside U₂, and that pX, pY and pW are limiting. Then the cone with vertex S over the stagewise gluing is limiting. The proof applies the imported criterion `isLimitOfCompatibleOpensPair`, for two compatible opens covering one stage, to the images of the two legs, with the three restricted cones made limiting by `isLimitCompatibleOpensConeOfIso`; `ι_gluePairFunctorCone_app_inter` is the leg equation of the third.

This is step (iii) of the one-affine-open step of Stacks Project Tag 07RN; the file also cites Tags 01YT and 01JA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepThreeLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
