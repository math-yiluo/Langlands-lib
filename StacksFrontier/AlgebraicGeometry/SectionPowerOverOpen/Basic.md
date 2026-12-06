# Powers of sections over an open and their nonvanishing loci

Module `StacksFrontier.AlgebraicGeometry.SectionPowerOverOpen.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme X, `nonvanishingLocusOn_congr` says that transport across an isomorphism of modules preserves the nonvanishing locus of a section over an open U. On each fibre the induced isomorphism preserves whether its image is zero.

For an invertible module L and `n, j ∈ ℕ`, `powSectionOn` takes a section of `L^(⊗n)` over U to its `(j + 1)`-st power in `L^(⊗n(j + 1))`. `powObjIsoTensorPow` recursively identifies the left-bracketed powers with the graded tensor powers, and `powSectionOnIso` compares the iterated power with the product exponent. `nonvanishingLocusOn_powSectionOn` and `nonvanishingOpenOn_powSectionOn` identify the loci and opens of the original and powered sections: a positive tensor power has nonzero fibre value exactly when the original does. `nonvanishingLocus_powSectionOn_top` is the global case; the section is raised to the positive power `j + 1`, even when its original tensor degree n is zero.

The module docstring also announces a product formula for loci and a bundled global form, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionPowerOverOpen/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionPowerOverOpen.nonvanishingLocusOn_tensorSection`, `Stacks.SectionPowerOverOpen.nonvanishingOpenOn_congr`, `Stacks.SectionPowerOverOpen.powNonvanishingOpen_powSectionOn_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
