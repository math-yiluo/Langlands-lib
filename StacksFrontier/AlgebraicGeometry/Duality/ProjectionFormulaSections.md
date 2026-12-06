# Sectionwise formula and local isomorphism tests for the projection formula

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The canonical map h_*G ⊗ H → h_*(G ⊗ h^*H) takes a local pure tensor x ⊗ y, mapped into the sheafification, to x tensored with the pullback-unit image of y. This is `projectionFormulaMap_unit_tmul`: the adjunction description first inserts the pullback-unit image of x, and the counit sends it back to x. The lemma `projectionFormulaMap_unique` shows that this pure-tensor formula determines the map, by the presheaf tensor product and sheafification universal properties.

The theorem `isIso_projectionFormulaMap_of_isOpenCover` detects invertibility when every restriction to an open cover is invertible, with no hypothesis on h, G or H. Its affine-opens variant `isIso_projectionFormulaMap_of_restrict_affineOpens` uses the affine cover; neither establishes the restricted isomorphisms. The instance `isAffineHom_morphismRestrict` proves that restricting an affine morphism over an open in its target is still affine.

The module docstring also announces a variant of the open-cover criterion for the ringed-space restriction functor; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.6.2 | `isAffineHom_morphismRestrict` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isOpenCover_moduleRestriction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
