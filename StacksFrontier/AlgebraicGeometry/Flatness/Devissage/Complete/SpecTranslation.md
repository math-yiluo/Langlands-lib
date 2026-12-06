# From geometric complete dévissage on spectra to ring-level dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.SpecTranslation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite-type ring map A → B, finite B-module N, and a prime q of B, `geometricCompleteDevissageAtGivesAlgebraic` turns a complete dévissage of the associated sheaf at q over Spec B → Spec A into an algebraic complete dévissage of N over that ring map.

The proof first takes global sections, then transports the resulting data along the two spectrum sections isomorphisms and the isomorphism between global sections of the associated sheaf and N. Naturality gives the ring-map compatibility, and linearity gives compatibility with the module action. The lemma `asIdeal_isoSpec_hom_spec` identifies the transported prime by contraction. This proves the geometric-to-algebraic direction of Tag 05I0 (2): `geometricCompleteDevissageAtGivesAlgebraic` is a proof of the proposition `GeometricCompleteDevissageAtGivesAlgebraic`, which `isFinitePresentation_isFlatOver_of_completeDevissageAt` takes as a hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/SpecTranslation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
