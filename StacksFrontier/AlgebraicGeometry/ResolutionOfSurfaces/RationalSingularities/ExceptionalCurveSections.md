# Global functions on the exceptional curve of a rational singularity

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalCurveSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`surjective_subschemeι_appTop_of_isZero_hgroup_one` shows that global functions lift across a closed immersion when the first cohomology of its ideal sheaf vanishes, by the ideal sheaf short exact sequence. For a rational surface singularity situation with ring `A`, `rationalSingularitySituationBlowUp` packages the blowup of `Spec A` in the maximal ideal as a new modification of the same base. Its global functions are `A` (`isIso_globalFunctions_blowUpToBase_residuePoint`), and `ker_exceptionalIdeal_subschemeι_appTop` identifies the kernel of restriction to the exceptional curve `E` with the maximal ideal under this comparison. The first cohomology of the exceptional ideal vanishes (`isZero_hgroup_one_exceptionalIdeal_residuePoint`), so restriction is onto and `isIso_globalSections_exceptionalDivisorToCentre_residuePoint` identifies `Γ(E, 𝒪_E)` with `κ = A/𝔪` via the structure morphism `E ⟶ Spec κ`.

`cohenMacaulayCurveSituationExceptionalDivisor` collects properness, dimension one and this global-sections isomorphism of `E ⟶ Spec κ` into a `CohenMacaulayCurveSituation`; that structure records no Cohen–Macaulay condition, and none is proved for `E` here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 X 2.2 | `cohenMacaulayCurveSituationExceptionalDivisor` | Curvetta clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalCurveSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
