# Isomorphism-invariant properties of fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IsoTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square of schemes with its base map invertible, `AlgebraicGeometry.morphismProperty_iff_of_isPullback_of_isIso` shows that a morphism property respecting isomorphisms holds for one vertical arrow if and only if it holds for the other. The upper horizontal map is invertible as a base change of an isomorphism, and composing or cancelling the two isomorphisms transfers the property. `prop_fiberToSpecResidueField_comp_iso_iff` applies this when the target of a morphism is replaced by an isomorphic scheme. `prop_fiberToSpecResidueField_of_morphismRestrict` applies it when the target is restricted to an open and the point lies in that open. In each case the fibre square has an invertible base map because the residue-field map is invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/IsoTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
