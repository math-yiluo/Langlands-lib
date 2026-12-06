# Sections of smooth morphisms are regular immersions

Module `StacksFrontier.AlgebraicGeometry.Divisors.Relative.SmoothSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let σ : S → X be a section of a scheme morphism f : X → S, so σ ≫ f = 𝟙 S. Then `isImmersion_of_comp_eq_id` proves that σ is an immersion by cancellation from its composite. If f is smooth, `isRegularImmersion_of_smooth_section` supplies that immersion instance and proves that σ is a regular immersion in the library's sense (`IsRegularImmersion`). It applies the library theorem `isRegularImmersion_of_smooth_of_smooth` (an immersion between schemes smooth over a common base is regular, Tag 067U) over S; the source is smooth over S because σ ≫ f is the identity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067R](https://stacks.math.columbia.edu/tag/067R) | `isRegularImmersion_of_smooth_section` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 1.10 | `isRegularImmersion_of_smooth_section` | section case |
| EGA | IV 17.12.3 | `isRegularImmersion_of_smooth_section` | necessity |
| SGA | 6 VII 4.2 | `isRegularImmersion_of_smooth_section` | more general |
| SGA | 6 VIII 1.3 | `isRegularImmersion_of_smooth_section` | more general |
| SGA | 6 VIII 2.4 | `isRegularImmersion_of_smooth_section` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Relative/SmoothSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
