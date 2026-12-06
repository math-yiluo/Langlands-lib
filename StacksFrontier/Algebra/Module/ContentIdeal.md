# Content ideals and projective modules

Module `StacksFrontier.Algebra.Module.ContentIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative semiring and `M` an `A`-module; for an ideal `I` the submodule `I M` is written `I • (⊤ : Submodule A M)`. `IsContentIdeal x I₀` says that `I₀` is the least ideal `I` with `x ∈ I • ⊤`, as `IsLeast`; flatness of `M` is not part of the definition. `isContentIdeal_of_forall_le` builds the predicate from its two halves, and `IsContentIdeal.mem_smul_top` and `IsContentIdeal.le_of_mem_smul_top` read them off.

`Submodule.exists_fg_le_of_mem_smul`: if `x ∈ I • N` for a submodule `N`, then `x ∈ J • N` for some finitely generated ideal `J ≤ I`, by induction on `x` as a sum of products `r • n`. With minimality this gives `IsContentIdeal.fg`: a content ideal is finitely generated. This is the statement of Tag 0ASB, which assumes `M` flat; no flatness is used here.

`exists_isContentIdeal_of_projective`: over a commutative ring, every element `x` of a projective module has a finitely generated content ideal. Projectivity gives a linear map `s : M →ₗ[A] (M →₀ A)` with `∑ (s x) y • y = x`; the ideal `I₀` spanned by the coordinates of `s x` satisfies `x ∈ I₀ • ⊤`, and if `x ∈ I • ⊤` then linearity of `s` puts every coordinate of `s x` in `I`.

The file's comments also announce that a map of flat modules over a local ring that is injective modulo the maximal ideal preserves content ideals, and the existence of content ideals in flat Mittag-Leffler modules; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0ASA](https://stacks.math.columbia.edu/tag/0ASA) | `IsContentIdeal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 XXII 5.1.1 | `IsContentIdeal` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/ContentIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 7 are kept. The 10 left out are not needed by the results for which the extract is made: `IsContentIdeal.unique`, `contentIdeal_fg`, `exists_isContentIdeal_of_flat_isMittagLeffler`, `exists_lid_rTensor_subtype_eq`, `exists_residueField_linearMap_of_lt`, `isContentIdeal_map_of_injective_mapQ_maximalIdeal`, `isMittagLeffler_ulift`, `lTensor_residueField_injective`, `mem_comap_range_iff_mem_smul_top`, `rTensor_ne_zero_of_isContentIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
