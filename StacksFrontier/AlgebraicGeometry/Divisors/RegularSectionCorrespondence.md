# Invariance of the zero scheme under an isomorphism of pairs

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module morphism `L → M` carrying a global section s to t, `zeroScheme_generators_subset` says over every open U that the values of linear functionals on `t|_U` are among those on `s|_U`. Precompose a functional with the section map and use its compatibility with restriction. This inclusion does not require invertibility.

For an isomorphism `L ≅ M` of invertible modules carrying s to t, `zeroScheme_eq_of_iso` gives equality of zero-scheme ideal data. The inverse sends t back to s by `Scheme.Modules.app_inv_app`, so both generator inclusions hold and their spans agree on affine opens. No regularity of either section is required.

The module docstring describes the bijection between effective Cartier divisors and isomorphism classes of invertible modules with a regular global section (Tag 01X0), and the uniqueness of the isomorphism 𝒪_X(Z(s)) ≅ L; the file contains neither, only the invariance of the zero scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01X0](https://stacks.math.columbia.edu/tag/01X0) | `AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection` | regular_section_divisor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionCorrespondence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 4 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
