# Proper models from a closed immersion and a descended proper morphism

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperModelFromClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a `LimitNoetherianSituation` over a nonempty directed preorder, let `f : X → Y` be over the limit. Suppose it factors through a closed immersion `X ↪ X′`, and `X′ → Y` is isomorphic over Y to the pullback of a proper, finitely presented `Z → H.W` along the map to the model of a good diagram H for Y. `AlgebraicGeometry.LimitNoetherianSituation.exists_properModel_of_isClosedImmersion` constructs good diagrams for `X, Y` at a common stage with a proper model morphism compatible with f. Use `Z → H.W` as the model morphism for X′, then transport the good diagram along the closed immersion.

For finally small index type and quasi-compact, quasi-separated, locally finite type structure maps of `X, Y` to the limit, `eventually_isProper_morphismAt_of_exists_properModel` applies the proper-model criterion to give eventual properness of the specified image-system morphism. The factorization through a descended proper morphism is a hypothesis, not a conclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperModelFromClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
