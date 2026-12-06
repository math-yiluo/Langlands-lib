# The unit case of the projection formula

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed-space morphism f : X → Y, `pullbackObjUnitIso` identifies f^*𝒪_Y with 𝒪_X, sending pullback-unit sections to their images under the ring map. The file proves that the comparison from pullback of a tensor sheaf to tensor of pullbacks is compatible with the right and left tensor unitors (`comparison_rightUnitor` and `comparison_leftUnitor`). It verifies this on local tensors and transports from the adjoint transpose.

The categorical lemma `adjunctionTensorMap_unitObj_comp` shows that the right-unit coherence makes the induced adjunction tensor map at the unit agree with the unitor after composing with the relevant isomorphisms. Naturality and the adjunction triangle identity give this calculation, so `isIso_adjunctionTensorMap_unitObj` proves invertibility. Applying it to modules with the right unitors gives the case H = 𝒪_Y of the canonical projection formula f_*G ⊗ H → f_*(G ⊗ f^*H) at any morphism of ringed spaces and any G (`isIso_adjunctionTensorMap_comparisonNatTrans_unit`); for schemes this is `isIso_projectionFormulaMap_unit`.

No affineness, quasi-compactness or quasi-coherence hypothesis is needed in this unit case. The left-unitor coherence is not used for it, and the module docstring's naturality of the left unitor and left-handed abstract reduction are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectionFormula.adjunctionTensorMap_leftUnitObj_comp`, `Stacks.RingedSpace.tensorSheafUnitLeftIso_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
