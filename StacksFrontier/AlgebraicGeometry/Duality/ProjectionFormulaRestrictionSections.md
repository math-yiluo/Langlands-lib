# Section formulas for restricting tensor, pullback and pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaRestrictionSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : X → Y, the file computes the unit of the restriction adjunction on a section over U as restriction to j(j⁻¹U) ⊆ U (`restrictUnit_eq`). If U lies in the image, every section over the resulting open is reached (`exists_restrictUnit_eq`); restriction between equal opens is invertible. `pullbackUnit_eq` writes the unit of j^* ⊣ j_* on sections as this restriction followed by Mathlib's comparison `restrictFunctorIsoPullback` of restriction with the abstract inverse image; `restrictFunctorIsoPullback_inv_pullbackUnit` is the inverse form.

The isomorphism `restrictTensorIso` identifies the restriction of a tensor sheaf with the tensor sheaf of the restrictions. Its section formulas show that a pure tensor mapped into the sheafification goes to the pure tensor of the restricted factors. This follows by applying the pullback comparison to pure tensors and identifying pullback with open restriction.

For a morphism f : X → S restricted over V ⊆ S, `restrictPushforwardIso_hom_restrictUnit` computes the pushforward comparison by the restriction map on sections of the original module. The formula `pullbackRestrictIso_hom_pullbackUnit` computes the pullback comparison on pullback-unit sections, using the equality of preimages from the commutative square. These formulas supply the section calculations for comparing projection-formula maps; they do not assert invertibility of those maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaRestrictionSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
