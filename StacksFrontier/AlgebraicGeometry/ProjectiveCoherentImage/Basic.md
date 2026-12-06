# Restricting higher direct images to open subschemes

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCoherentImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism f : X → S and an open V in S, `restrictedMorphism_eq` proves that the ringed-space restricted morphism equals Mathlib's `f ∣_ V`, and `restrictFunctorIso` gives an isomorphism between Mathlib's restriction of module sheaves to an open and the ringed-space one. The morphisms agree because both become the same composite after the inclusion of V, a monomorphism; the restriction functors are pushforwards whose structure-sheaf comparisons agree.

`higherDirectImageRestrictIsoScheme` gives a natural isomorphism: restricting to f⁻¹(V) and taking the p-th higher direct image along `f ∣_ V` agrees with taking the p-th higher direct image along f and restricting to V. It transports the ringed-space restriction theorem (Tag 01E5) through those comparisons. `higherDirectImageRestrictPlusIso` rewrites it using the bounded-below derived convention in the integer degree given by a natural number p, and `higherDirectImageRestrictObjIso` evaluates the natural isomorphism at a specified module sheaf.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCoherentImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
