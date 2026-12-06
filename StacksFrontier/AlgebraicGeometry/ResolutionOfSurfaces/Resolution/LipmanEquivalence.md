# Regular alterations and normal completed singular stalks

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a two-dimensional integral Noetherian scheme Y, the composite of a chain of normalized blowups is a modification (`isModification_of_normalizedBlowUpChain`), so a resolution by normalized blowups is an ordinary resolution (`exists_resolution_of_hasResolutionByNormalizedBlowUps`). An ordinary resolution of an integral Noetherian scheme, of any dimension, is an alteration with regular source (`isAlteration_of_isResolution`, `exists_regular_alteration_of_exists_resolution`).

Conversely, `finite_normalization_and_normal_completions_of_exists_regular_alteration` shows that if Y has an alteration with regular source, then the normalization of Y is finite, its singular locus is finite, and the completed local rings at those singular points are normal. The argument lifts the alteration to the normalization, places the singular locus in the image of the locus where the alteration is not flat, which consists of closed points, and base changes the alteration to the spectrum of each local ring to prove normality of the completion (Tags 0BGI, 0BGH). These are three of the four implications of Lipman's theorem; the implication back from the last condition is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/LipmanEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
