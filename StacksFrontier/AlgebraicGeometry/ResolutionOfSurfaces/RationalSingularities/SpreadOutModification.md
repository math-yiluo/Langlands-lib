# Normality of a spread-out modification from the local spectrum

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.SpreadOutModification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a normal modification of the spectrum of a domain, and take a nongeneric closed point x of X. Given a proper morphism over X which is an isomorphism away from x and whose pullback to Spec 𝒪_{X,x} is a normal modification, `isNormal_and_isModification_of_isPullback_fromSpecStalk` shows that the spread-out scheme is normal and its composite to the original spectrum is a modification. Off x normality is inherited from X; at points above x the flat local-spectrum comparison identifies the stalks with those on the normal local modification. Birationality and integrality are checked using the common dense open and the integral local modification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/SpreadOutModification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
