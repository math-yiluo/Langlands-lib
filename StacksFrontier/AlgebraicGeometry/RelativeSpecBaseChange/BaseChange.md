# The canonical base-change comparison of direct-image algebras

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X over S and a morphism g : T → S, the projection X ×_S T → X, as a morphism over S (`baseChangeProjection`), induces a map of direct-image algebras over S. The definition `baseChangeAlgebraHom` is its adjunct under the pullback–pushforward adjunction of algebra sheaves: the comparison from the algebra pullback along g of the direct-image algebra of X to the direct-image algebra of X ×_S T → T.

`algebraPullbackMap_comp_baseChangeAlgebraHom` says that the canonical map from the inverse image of the direct-image algebra of X to its algebra pullback, followed by `baseChangeAlgebraHom`, is the inverse-image comparison `pushforwardBaseChangeMap` on underlying ring sheaves. No affineness is needed for the construction, and the file makes no claim of invertibility.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
