# Standard-open covers of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BasicOpenLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme X and finitely many global functions gᵢ, `Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top` identifies the standard-open cover predicate on Spec Γ(X,𝒪_X) with the statement that the corresponding basic opens of X cover X. Both conditions express that the functions generate the unit ideal: the proof rewrites both sides through Mathlib's unit-ideal criteria for basic opens of a spectrum and of an affine scheme.

The module docstring also announces a partition of unity for a standard open cover and closed immersions of X and of the members of the cover into affine spaces over S; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BasicOpenLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isClosedImmersion_affineSpace_basicOpen_ι_comp`, `AlgebraicGeometry.exists_isClosedImmersion_affineSpace_of_isStandardOpenCoverOfSpectrum`, `PrimeSpectrum.IsStandardOpenCoverOfSpectrum.exists_sum_mul_eq_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
