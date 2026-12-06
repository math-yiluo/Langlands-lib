# Powers of homogeneous sections and their nonvanishing opens

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjOverlap.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme module L and a homogeneous section a of degree d, `Stacks.SectionRingProjOverlap.of_pow_eq_of_powSec` identifies the k-th power of the direct-sum class of a with the class in degree dk of `powSec L a k`. Induct on k using the degree-zero unit and the multiplication rule for summand inclusions. This formula does not require L invertible.

If L is invertible and `k ≥ 1`, the nonvanishing open of the section power is the original open (`nvOpen_powSec_of_one_le`), by the equality of their nonvanishing loci. The equality is on X, not a statement about the corresponding opens of Proj.

The module docstring also announces product and power rules for the charts `D₊(a)` of Proj and their transfer along a morphism to Proj; these are not in the file.

## References

Stacks Project, Tag 01PZ, Tag 01Q1, Tag 01CV, and Tag 01CY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjOverlap/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SectionRingProjOverlap.apply_of_pow`, `Stacks.SectionRingProjOverlap.nvLocus_apply_of_pow`, `Stacks.SectionRingProjOverlap.preimage_projBasicOpen_eq_nvOpen_mul`, `Stacks.SectionRingProjOverlap.preimage_projBasicOpen_eq_nvOpen_powSec`, `Stacks.SectionRingProjOverlap.projBasicOpen_of_mul`, `Stacks.SectionRingProjOverlap.projBasicOpen_of_powSec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
