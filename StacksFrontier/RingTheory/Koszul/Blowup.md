# An affine blowup chart for an H₁-regular sequence

Module `StacksFrontier.RingTheory.Koszul.Blowup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an H₁-regular sequence `f₀,…,fₙ` generating `I`, the affine blowup algebra `R[I/f₀]` is isomorphic over `R` to the polynomial ring in `n` variables modulo the relations `f₀ Xᵢ - fᵢ₊₁`, with the variables indexed from zero (`Koszul.exists_affineBlowup_algEquiv_mvPolynomial_quotient_of_isH1Regular`, stated as `Nonempty` of the isomorphism type). Here `R[I/f₀]` is `affineBlowupAlgebraAway`, a subalgebra of the localization at `f₀`. The chart map sends each variable to the corresponding fraction. Its kernel is initially a saturation of the relation ideal; the proof uses H₁-regularity after an elementary change of generators to show that multiplication by `f₀` is injective on the proposed quotient, so no saturation is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BIQ](https://stacks.math.columbia.edu/tag/0BIQ) | `exists_affineBlowup_algEquiv_mvPolynomial_quotient_of_isH1Regular` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Blowup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Koszul.isH1Regular_relationSequence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
