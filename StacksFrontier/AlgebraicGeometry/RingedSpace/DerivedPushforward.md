# Unbounded derived direct image on a ringed space

Module `StacksFrontier.AlgebraicGeometry.RingedSpace.DerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism f of ringed spaces induces degreewise pushforward of complexes of modules. Composing that functor on the homotopy category with localization of the target gives `pushforwardToDerivedCategory`. Its pointwise right derived functor exists (`pushforwardToDerivedCategory_hasRightDerivedFunctor`) on the unbounded derived category because each complex has a K-injective resolution. The file defines this derived direct image `derivedPushforward` and its canonical comparison `derivedPushforwardUnit` from degreewise pushforward, and proves the comparison invertible on K-injective complexes (`isIso_derivedPushforwardUnit_app_of_isKInjective`). Thus one computes the derived image by applying ordinary pushforward to a K-injective resolution before passing to the derived category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RingedSpace/DerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
