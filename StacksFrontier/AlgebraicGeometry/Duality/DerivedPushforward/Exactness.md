# Triangulated derived pushforward and the generator-family adjoint criterion

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes f : X → Y and any models `HasDerivedCategory.{w}` of D(𝒪_X) and D(𝒪_Y), the instances `commShift_derivedPushforward` and `isTriangulated_derivedPushforward` make Rf_* commute with shifts and be triangulated. The shift compatibility is the canonical one of a right derived functor; triangulatedness holds because every complex of 𝒪_X-modules has a K-injective resolution (Tag 079P).

The remaining statements use the locally small models of D(𝒪_X) and D(𝒪_Y). `isClosedUnderIsomorphisms_derivedQuasicoherent` shows that the objects with quasi-coherent cohomology are closed under isomorphism. If Rf_* preserves quasi-coherent cohomology, `quasiCoherentDerivedPushforwardCompιIso` compares the restricted functor composed with the inclusion to the ambient functor after inclusion. This comparison transports the shift compatibility and triangulated structure to the restricted functor (`commShift_quasiCoherentDerivedPushforward`, `isTriangulated_quasiCoherentDerivedPushforward`).

Consequently `isLeftAdjoint_quasiCoherentDerivedPushforward_of_generatorFamily` applies Brown representability without asking for these two structures again. It still assumes coproduct preservation by the restricted functor and a family of compact objects whose shifts detect zero objects by right orthogonality. Under these hypotheses the restricted functor has a right adjoint. This is the argument of Tag 0A9E with Tags 08D5, 08DZ and 09IS as hypotheses. The variant with a single compact generator, announced in the module docstring, is absent.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.isLeftAdjoint_quasiCoherentDerivedPushforward_of_compactGenerator`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
