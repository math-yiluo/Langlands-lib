# The two open legs over the stage–subalgebra index

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StageLeg`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a diagram of commutative rings on a preorder K, Dw a diagram of schemes on the order dual of K, and γ k : Dw k ⟶ Spec F(k) morphisms compatible with the transitions. `Stacks.StageSubalgebra.overlapDiagram` reindexes Dw on the order dual of the preorder of pairs (k, A) of a stage and a selected subalgebra. `Stacks.StageSubalgebra.specLeg` is the natural transformation from it to the spectra of the subalgebras whose component at (k, A) is Dw k ⟶ Spec F(k) ⟶ Spec A (`specLeg_app`). Naturality follows from the compatibility of γ and `Stacks.StageSubalgebra.inclusionHom_comp_val`, which says that the inclusions of the subalgebras commute with the transitions.

For families b k : Fin n → F(k), `Stacks.StageSubalgebra.ChartedAt b` selects the subalgebras charted by b k in the sense of `IsChartedSubalgebra` (read off a pair by `isChartedSubalgebra_sub`). If each γ k is an open immersion whose image contains the standard opens D(b k l) and is covered by them, `Stacks.StageSubalgebra.isOpenImmersion_specLeg_app` and `Stacks.StageSubalgebra.opensRange_specLeg_app` make each component an open immersion with image the union of the same standard opens in Spec A. If moreover the transitions of F send b k l to b k′ l, `Stacks.StageSubalgebra.preimage_opensRange_specLeg` makes these images inverse images of one another along the transitions, by the formula for inverse images of standard opens.

The other leg `Stacks.StageSubalgebra.openInclusionLeg` is the inclusion of a family of opens of the stages of a second diagram, compatible by inverse image, reindexed on the same pairs. Its components are open immersions, and `Stacks.StageSubalgebra.preimage_opensRange_openInclusionLeg` gives its inverse-image property from the compatibility of that family. The stages, the rings and the schemes share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageLeg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
