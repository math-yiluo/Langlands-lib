# The generic kernel and balanced relations of a formal arc

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.GenericKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ArcBlowupSequence` records stages of blowing up the closed arc images and compatible arc lifts starting at the spectrum of the given source ring.

For a surjection from a two-dimensional Noetherian local domain to a DVR, the arc's generic image is the kernel prime. If the local ring at that image is regular and a nonempty family generates the kernel, `exists_generic_generator_in_family` finds a member generating the localized kernel. The kernel has height one, and its maximal ideal after localization is principal by regularity.

For a finite nonempty family xᵢ in the kernel p and a chosen member generating the kernel after localization at p, `exists_balanced_power_relations` gives a common power aᴺ and possibly a new index k such that aᴺxᵢ is a multiple of aᴺxₖ modulo p² for every i. Here a lifts a uniformizer. Denominator clearing and the valuation of the nonzero denominators in the quotient DVR produce the common exponent.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/FormalArcs/Basic/GenericKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_power_relation_with_two_exponents`, `AlgebraicGeometry.regular_generic_stalk_first`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
