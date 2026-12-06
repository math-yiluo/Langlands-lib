# Cohomology under a closed immersion as vector spaces

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, a scheme X with a morphism f : X → Spec k, a closed immersion i : Z → X and an 𝒪_Z-module G, `cohomologyOverFieldPushforwardIsoOfIsClosedImmersion` identifies Hⁿ(Z, G), with Z over k through i ≫ f, with Hⁿ(X, i_*G) as k-vector spaces for each n ≥ 0. The comparison over the rings of global sections restricts to k because the two scalar restrictions compose along Z → X → Spec k. The isomorphism is linear over k, not just additive.

The module docstring also announces the transport of finite dimensionality across this isomorphism and a case of Tag 02O6; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/OverField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finiteDimensional_cohomologyOverField_pushforward_of_isClosedImmersion`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_pushforward_of_isFinite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
