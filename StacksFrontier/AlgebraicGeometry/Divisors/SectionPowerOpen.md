# Nonvanishing opens of local sections and their positive powers

Module `StacksFrontier.AlgebraicGeometry.Divisors.SectionPowerOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M on X, an open U and `s ∈ Γ(U, M)`, `mem_nonvanishingLocusOn_secPow_iff` and `nonvanishingLocusOn_secPow` identify the nonvanishing loci of s and its `(k + 1)`-st tensor power. Induction uses the fibrewise assertion that a pure tensor has nonzero class exactly when both factors do. The power indexed by `k = 0` is the original section, not a zeroth power.

For any module, `image_nonvanishingLocus_restrictSection` identifies the locus on U, viewed in X, with the image of the global-section locus on the open subscheme. For an invertible module that latter locus is open; since `U ↪ X` is open, `isOpen_nonvanishingLocusOn` gives openness in X. `nonvanishingOpenOn` bundles this open, contained in U, and `nonvanishingOpenOn_eq_image` gives its image description. `isAffineOpen_nonvanishingOpenOn_iff` compares affineness on both sides using the open immersion. The power law for these bundled opens, which the module docstring also lists, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/SectionPowerOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionPowerOpen.nonvanishingOpenOn_secPow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
