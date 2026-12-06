# Open images as restricted diagrams

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.CutOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ν : E ⟶ D be a natural transformation of diagrams of schemes whose components are open immersions, and let V be a family of opens V j ⊆ D j with `D.map u ⁻¹ᵁ V k = V j` for every u : j ⟶ k and V j equal to the image of `ν.app j`. `compatibleOpensDiagramIso` is a natural isomorphism from E to the subdiagram of D cut out by V. Its component at j is the isomorphism `IsOpenImmersion.isoOfRangeEq` between two open immersions with the same image; `compatibleOpensDiagramIso_hom_app_ι` says that composing it with the inclusion of V j gives `ν.app j`, and naturality follows from that of ν after cancelling the inclusion.

For open immersions f : W ⟶ X and g : W ⟶ Y, `Scheme.gluePair_opensRange_inf` says that in the gluing of X and Y along W the images of the two legs meet exactly in the image of W. The proof uses the criterion for two points of the two pieces to have the same image.

For natural transformations α : Dw ⟶ Dx and β : Dw ⟶ Dy with open-immersion components, glued stagewise by `gluePairFunctor α β`, `compatibleOpens_gluePairFunctorInl` shows that the images of the first leg form a family compatible by inverse image, assuming that the images of β do; `compatibleOpens_gluePairFunctorInr` does the same for the second leg, assuming it of α; and `compatibleOpens_gluePairFunctorInter` gives it for the intersections under both assumptions. The first two come from the pullback squares of the stagewise gluing. The instance `isOpenImmersion_comp_gluePairFunctorInl_app` makes the components of α followed by the first leg open immersions.

The identifications of the restrictions of the glued diagram with the two diagrams and with the common diagram, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/CutOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.gluePairFunctorInlIso`, `AlgebraicGeometry.gluePairFunctorInrIso`, `AlgebraicGeometry.gluePairFunctorInterIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
