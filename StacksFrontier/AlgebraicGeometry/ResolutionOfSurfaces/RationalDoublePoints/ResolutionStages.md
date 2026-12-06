# The initial stage of a rational double point resolution

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ResolutionStages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local ring of dimension two, every prime other than the maximal ideal has height at most one (`height_le_one_of_ne_maximalIdeal`). In a normal Noetherian ring the localization at a prime of height at most one is regular (`isRegularLocalRing_localization_of_isNormalRing`, half of Serre's criterion, Tag 031S), and regularity of a localization agrees with that of the corresponding stalk of the spectrum (`isRegularLocalRing_stalk_spec_iff`). Thus for a two-dimensional normal Noetherian local domain the singular locus of the spectrum is contained in the closed point (`singularLocus_spec_subset_closedPoint`) and is finite (`finite_singularLocus_spec`). The spectrum of a regular local ring is regular (`isRegular_spec_of_isRegularLocalRing`).

Let A be a two-dimensional normal Nagata local domain defining a rational singularity, with normal domain completion, and Gorenstein; A is not assumed singular. `isNormal_and_finite_singularLocus_and_exists_situation` states that Spec A is normal with finite singular locus, that if A is regular the empty sequence of blowups ends in a regular scheme, and that the stalk at each singular point is isomorphic to the ring of a rational double point situation. The only possible singular stalk is the original ring at its closed point. Beyond the empty sequence, no blowup sequence is constructed in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/ResolutionStages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
