# Comparing the quotient and localization models of a blowup chart

Module `StacksFrontier.RingTheory.AffineBlowup.ChartEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a in I, the affine chart can be represented by formal fractions x/aⁿ with x in Iⁿ, identifying equal fractions up to multiplication by a further power of a. The map `blowupToAway` sends these classes into the localization away from a. The fraction equality criterion `awayDiv_eq_awayDiv_iff` (equality of x/aⁿ and y/aᵐ in the localization means aᵏ(aᵐx − aⁿy) = 0 for some k) proves injectivity (`blowupToAway_injective`) without assuming the base ring is a domain, and the range is the subalgebra `affineBlowupAlgebra I a ha` of fractions with numerator in the appropriate power of I (`range_blowupToAway`). Thus `blowupEquivAffineBlowupAlgebra` identifies the quotient model with that subalgebra as R-algebras.

The module docstring also announces the comparison with the image model in the fraction field of a domain and the transfer of the nonzero-fibre condition; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 13 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
