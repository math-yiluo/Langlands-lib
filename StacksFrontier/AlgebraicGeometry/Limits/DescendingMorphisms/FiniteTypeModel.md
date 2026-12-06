# Good diagrams over Noetherian inverse limits

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.FiniteTypeModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be the limit of a directed inverse system of Noetherian schemes with affine transitions. A good diagram presents a scheme over S as a closed subscheme of the base change of a finite-type stage model.

In `AlgebraicGeometry.LimitNoetherianSituation`, `GoodDiagram` bundles the stage Sᵢ, a morphism W ⟶ Sᵢ that is locally of finite type and quasi-compact, a map X ⟶ W, commutativity over Sᵢ, and the closed-immersion property of `GoodDiagram.induced`, the pullback lift from X to the base change of W to S. `nonempty_goodDiagram_of_isClosedImmersion` constructs the bundle from such a closed immersion over S by composing with the projection to W.

The stages are Noetherian and the transition morphisms affine, as instances. `isAffineHom_π`, `compactSpace_limitScheme`, and `quasiSeparatedSpace_limitScheme` give affine limit projections and a quasi-compact, quasi-separated limit when the index is essentially small in the scheme universe. The proofs use the cofiltered limit results with independent index universes. The corresponding relative properties over S also imply the absolute properties of the source.

`nonempty_goodDiagram_of_exists_model` is a conditional reduction of the existence statement. It assumes `h01ZG`, a closed embedding over S into a finitely presented scheme, and `h01ZM`, descent of such finitely presented schemes to a stage. Finite presentation in both is the library's own predicate `FinitePresentation`, the conjunction of Mathlib's local finite presentation, quasi-compactness and quasi-separatedness. Composing the embedding with the supplied base-change isomorphism gives the required closed immersion. The bundle itself is defined for the directed index without a smallness hypothesis.

References are Tag 0CNM for the limit situation, Tag 0CNP for good diagrams, and Tag 0CNN for their existence. The two inputs are Tag 01ZG and Tag 01ZM (1). The comments also cite Tag 01T1 for finite type.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/FiniteTypeModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
