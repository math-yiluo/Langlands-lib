# The exact sequence of the zero scheme of a section

Module `StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible module on a scheme X, s a global section, f : 𝒪_X → L multiplication by s, and i : Z(s) → X the inclusion of its zero scheme. `pullbackGlobalSections_subschemeι_zeroScheme_eq_zero` proves i^*s = 0 by the universal property of the zero scheme; `sectionsMap_unit_zeroScheme_eq_zero` deduces that the unit g : L → i_* i^* L kills s over every open, and `section_comp_unit_zeroScheme_eq_zero` that f ≫ g = 0.

`smul_eq_zero_of_mem_ker_subschemeι`: if p : L → M is an epimorphism killing s, every function in the kernel of the comorphism of i annihilates every section of M. The proof lifts sections of M locally (`isLocallySurjective_mapPresheaf_of_epi`: an epimorphism of 𝒪_X-modules is locally surjective on sections) and reads the ideal of Z(s) as the principal ideal of the coordinate of s in a local trivialization of L. Applied to the cokernel of f, an imported criterion for closed immersions then makes the unit at the cokernel an isomorphism.

`exists_cokernelIso_of_isIso_unit_app` is the categorical step: for an adjunction P ⊣ R between categories with zero morphisms, both functors preserving them and P preserving the cokernel of f : M → N, if f is killed by the unit at N and the unit at the cokernel of f is invertible, then R(P N) is the cokernel of f, compatibly with the unit. Thus `exists_cokernelIso_unit_zeroScheme` identifies coker f with i_* i^* L through g, for any section s. `shortExact_zeroScheme_of_isRegularSection` gives the short exact sequence 0 → 𝒪_X → L → i_* i^* L → 0 when s is regular in the library's sense (`StacksIsRegularSection`), which supplies monicity of f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C6K](https://stacks.math.columbia.edu/tag/0C6K) | `exists_cokernelIso_unit_zeroScheme` | regular_section_sequence |
| [0C6K](https://stacks.math.columbia.edu/tag/0C6K) | `shortExact_zeroScheme_of_isRegularSection` | regular_section_sequence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
