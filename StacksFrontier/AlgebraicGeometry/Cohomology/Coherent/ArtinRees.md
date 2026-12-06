# A uniform Artin–Rees bound for coherent sheaves

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.ArtinRees`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be Noetherian, let `F` be coherent, and let `G ⊆ F` and `I ⊆ 𝒪_X` be quasi-coherent submodules. The theorem `exists_ideal_pow_smul_inf_eq` gives a single integer `c ≥ 0` such that for every affine open `U` and `n ≥ c`, the section modules satisfy
`I(U)ⁿΓ(U,F) ∩ G(U) = I(U)ⁿ⁻ᶜ · (I(U)ᶜΓ(U,F) ∩ G(U))`.

The affine lemma `exists_local_shift`, which needs only `X` locally Noetherian, uses module Artin–Rees over the Noetherian ring of sections, where the module of sections of `F` is finite by `moduleFinite_sections`. Enlarging a valid constant preserves the identity, so taking the maximum along a finite affine cover yields a common constant there. Both sides commute with passage to basic opens by localization of the submodules (`submodule_sections_localized`: the sections of a quasi-coherent submodule over a basic open are the localization of its sections over the affine open) and exactness of localization. Since two submodules that agree after localization at a spanning family of elements are equal, comparing on basic opens carries the identity from the cover to every affine open.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YA](https://stacks.math.columbia.edu/tag/01YA) | `exists_ideal_pow_smul_inf_eq` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 7.3.2.1 | `exists_ideal_pow_smul_inf_eq` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/ArtinRees.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
