# Regularity of the blowup of a regular local surface

Module `StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceBlowup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a regular local ring `A` of Krull dimension two, `isRegular_blowUp_maximalIdeal` proves that the blowup of `Spec A` at the closed point is regular in the sense of `StacksIsRegular`: every point has an affine open neighbourhood whose ring of sections is a regular ring. The centre is the ideal sheaf associated to the maximal ideal using the global sections identification with `A`.

The maximal ideal has two generators `x, y` forming a regular sequence; the corresponding two standard affine opens cover the blowup. The chart at `x` is presented as `A[T]/(xT−y)`. Its reduction modulo the image of `x` is a polynomial ring over the residue field, hence regular. Where `x` is inverted the chart is the localization of `A`, also regular. The criterion `isRegularRing_of_quotient_away` combines the two cases: a Noetherian domain `B` containing a regular ring `R`, in which every element times some power of a nonzero `x ∈ R` comes from `R`, is regular as soon as `B/xB` is; at primes containing `x` it uses that `x` is a nonzerodivisor. The other chart is handled by swapping the generators.

The images of the two charts are such neighbourhoods. The irreducibility mentioned in the module description is not asserted by a theorem in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AGR](https://stacks.math.columbia.edu/tag/0AGR) | `isRegular_blowUp_maximalIdeal` | regularity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/RegularSurfaceBlowup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.irreducibleSpace_blowUp_maximalIdeal`, `Stacks.Blowup.center_ne_bot`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
