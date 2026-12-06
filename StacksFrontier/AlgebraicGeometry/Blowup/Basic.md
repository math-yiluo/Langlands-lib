# The blowup of the spectrum of a ring

Module `StacksFrontier.AlgebraicGeometry.Blowup.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal `I` of a commutative ring `R`, `blowUpSpec I` is `Proj` of the Rees algebra `⨁_{n ≥ 0} Iⁿ` with the grading `reesGrading I`. `toSpec I` is `Proj.toSpecZero` followed by the isomorphism `Spec` of `reesGradingZeroEquiv I`, which identifies `R` with the degree-zero part; the file also records the scalar tower `R`, `reesGrading I 0`, `reesAlgebra I`. `instIsSeparatedToSpec` gives separatedness: `Proj 𝒜 ⟶ Spec 𝒜₀` is separated for every grading, and composing with an isomorphism preserves this. No finite generation of `I` is needed. The module docstring also announces properness over a Noetherian base, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XV 2.1.1 | `blowUpSpec` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Blowup.instCompactSpaceCarrierCarrierCommRingCatBlowUpSpecOfIsNoetherianRing`, `Stacks.Blowup.instFiniteTypeReesGradingZero`, `Stacks.Blowup.instIsProperToSpec`, `Stacks.Blowup.over`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
