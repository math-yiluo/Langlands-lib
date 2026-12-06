# Transport between local and scheme blowups at a closed point

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpPointTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local ring `A`, a closed point `p` of a scheme `X` and a ring isomorphism `e : A ≃+* 𝒪_{X,p}`, `specToOfRingEquivStalk` is the morphism `Spec A ≅ Spec 𝒪_{X,p} ⟶ X`; it is flat and a preimmersion (instances) and carries the closed point to `p` (`specToOfRingEquivStalk_closedPoint`). `comap_specToOfRingEquivStalk_vanishingIdeal` pulls the vanishing ideal sheaf of `p` back to the maximal ideal sheaf of `A`. Flat base change for blowups (Tag 0805) gives the pullback square of `exists_isPullback_blowUp_maximalIdealSheaf`, with the comparison of blowups again a flat preimmersion.

`maximalIdealBlowUpStalkHom A z` is the canonical homomorphism from `A` to the local ring at a point `z` of the blowup of `Spec A` in the maximal ideal. `stalkMap_stalkMap_eqRec_eq_maximalIdealBlowUpStalkHom`: for any commutative square from that blowup over `Spec A ⟶ X`, the stalk maps send `e a` to `maximalIdealBlowUpStalkHom A z a`.

`exists_blowUp_point_of_maximalIdealSheaf` sends a point over the closed point of `Spec A` to one over `p`, with a ring isomorphism of local rings compatible in this sense, and with closed image if the original point was closed. `exists_maximalIdealSheaf_point_of_blowUp` lifts points over `p` in the other direction using the pullback, with the same kind of isomorphism. In both, the isomorphism is the stalk map of the flat preimmersion between the blowups.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpPointTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eq_closedPoint_of_specToOfRingEquivStalk_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
