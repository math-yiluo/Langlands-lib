# The twisted exceptional divisor exact sequence

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the blowup of a local ring `A` in its maximal ideal, let `E` be the exceptional divisor, `i : E ⟶ X` its inclusion and `ℐ` its ideal sheaf. For `n ≥ 0` the power `ℐⁿ` is an effective Cartier divisor (`isEffectiveCartierDivisor_exceptionalIdealPow`), and tensoring the ideal sheaf sequence of `E` by `ℐⁿ` gives `exceptionalTwistedSequence`, short exact by `shortExact_exceptionalTwistedSequence`, with middle term `ℐⁿ`. Its first term is identified with the ideal sheaf of `ℐ·ℐⁿ` (`exceptionalTwistedSequenceIsoOne`) and its last term with `i_*𝒪_E(n)` (`exceptionalTwistedSequenceIsoThree`). `exceptionalTwistedSequence_f_comp_idealInclusion`: the first arrow followed by the inclusion into the structure sheaf is the inclusion of the product ideal. The last-term identification uses `pullbackExceptionalIdealPowIso`, `i^*ℐⁿ ≅ 𝒪_E(n)`. No hypothesis is placed on `A`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpDualizing.exceptionalTwistedSequence_X₂`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
