# Generic freeness for finitely presented modules

Module `StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.FinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves generic freeness in the finitely presented setting: over a domain R, a finitely presented module over a finitely presented R-algebra becomes free after inverting a single nonzero element of R. It is one of four parts of the development of generic flatness; the overview and implementation notes of the whole are in `StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian`.

## Main result

`Module.FinitePresentation.exists_ne_zero_free_localizedModule_away` (Tag 051S): let R be a domain, S a finitely presented R-algebra and M a finitely presented S-module, with the R-module structure on M coming from R → S. Then there is f ∈ R, f ≠ 0, such that for every localization R_f of R away from f and every localization M_f of M at the powers of f, M_f is free over R_f.

## Proof

Write S as a quotient of P = R[x₁, …, xₙ], so that M ≅ P^t/K as a P-module, with K finitely generated. The coefficients of the generators of K generate a ℤ-subalgebra R₀ ⊆ R, which is of finite type over ℤ and so Noetherian (and a domain, as a subring of R). The descended generators define a finite R₀[x]-module M₀ whose base change along R₀ → R is M. Generic freeness over a Noetherian domain (Tag 051R, the result `Module.exists_ne_zero_free_localizedModule_away` of the Noetherian part) gives f₀ ≠ 0 in R₀ with the localization of M₀ at f₀ free, and freeness passes to M_f for the image f of f₀.

Private helpers record the needed facts about base change: of a finite free module, of a quotient module, after composing with an isomorphism, and along a pushout of base rings; and that freeness of a localization is preserved by base change from R₀ to R (`free_of_isBaseChange`).

## Watch for

- The localizations in the conclusion are abstract: freeness is asserted for every model of R_f and M_f, characterized by `IsLocalization.Away` and `IsLocalizedModule`, not for Mathlib's `Localization.Away` alone.

## References

Tags 051S, 051R and the section Tag 051Q.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [051S](https://stacks.math.columbia.edu/tag/051S) | `exists_ne_zero_free_localizedModule_away` | The localizations are abstract: the conclusion asserts freeness over every model `Rf` of `R_f` and `Mf` of `M_f`, pinned by `IsLocalization.Away` and `IsLocalizedModule`. The `R`-module structure on `M` is the one induced by `R → S`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.9.4 | `exists_ne_zero_free_localizedModule_away` | affine, free case |
| EGA | IV 8.9.4.1 | `exists_ne_zero_free_localizedModule_away` |  |
| EGA | IV 11.4.6 | `exists_ne_zero_free_localizedModule_away` | special case |
| EGA | IV 6.9.2 | `exists_ne_zero_free_localizedModule_away` | more general |
| SGA | 1 IV 6.7 | `exists_ne_zero_free_localizedModule_away` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/Ring/Epi/GenericFlatness/FinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
