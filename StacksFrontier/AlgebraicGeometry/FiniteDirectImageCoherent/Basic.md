# Coherence of finite direct image

Module `StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite morphism f : X ⟶ S and a quasi-coherent module F of finite type on X, `moduleFinite_sections_pushforward_of_isFinite` shows that the sections of f_*F over an affine open V of S form a finite Γ(S, V)-module. The inverse image f⁻¹V is affine, the sections of F there are finite over Γ(X, f⁻¹V), and Γ(X, f⁻¹V) is finite over Γ(S, V), so finiteness composes.

`specModuleIsoSections` identifies the module `specModule F hU` attached to an affine open U with the module of sections Γ(F, U), and `isFiniteTildeOn_of_moduleFinite_sections` deduces that a quasi-coherent module whose sections over an affine open are finite satisfies the library's affine finiteness condition `IsFiniteTildeOn` there.

If S is locally Noetherian and F is coherent, `isCoherent_pushforward_of_isFinite` (an instance) shows that f_*F is coherent, by the imported coherence criterion `CoherenceCriteria.isCoherent_of_isFiniteTildeOn` applied on every affine open.

The vanishing and coherence of the higher direct images along a finite morphism announced in the module docstring are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y6](https://stacks.math.columbia.edu/tag/01Y6) | `isCoherent_pushforward_of_isFinite` | the direct image is coherent |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 3.2.2 | `isCoherent_pushforward_of_isFinite` | finite case |
| EGA | III 4.8.6 | `isCoherent_pushforward_of_isFinite` | scheme case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteDirectImageCoherent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_higherDirectImage_of_isFinite`, `Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_higherDirectImage_zero_iff`, `Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_rightDerived_of_isFinite`, `Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isZero_higherDirectImage_of_isFinite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
