# Exact gluing of modules on a principal-open cover

Module `StacksFrontier.RingTheory.Module.Localization.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsLocalizedModule.Away.injective_pi_and_exact_of_span_range_eq_top` (Stacks 00EK): let `R` be a commutative semiring, `M` an `R`-module and `f : ι → R` a family, of any index type, generating the unit ideal. Let `g i : M → M_{fᵢ}` be localizations away from `fᵢ`, and `l i j : M_{fᵢ} → M_{fᵢfⱼ}`, `r i j : M_{fⱼ} → M_{fᵢfⱼ}` maps with `l i j ∘ g i = r i j ∘ g j` a localization away from `fᵢfⱼ`. Then `M → ∏ᵢ M_{fᵢ}`, `m ↦ (g i m)ᵢ`, is injective, and the sequence `M → ∏ᵢ M_{fᵢ} → ∏_{(i,j)} M_{fᵢfⱼ}`, the second map being `(xᵢ) ↦ l i j xᵢ − r i j xⱼ`, is exact. Any models of the localizations may be used.

For injectivity, an element dying in every `M_{fᵢ}` is killed by a power of each `fᵢ`, and these powers still generate the unit ideal. For exactness, write `1 = ∑_{i ∈ t} cᵢfᵢ` with `t` finite. Over `t`, clear denominators of a compatible family with one exponent, make the overlap identities hold in `M` after multiplying by a further power, and glue with a partition of unity `1 = ∑ dᵢfᵢ^{P+K}`. For `j` outside `t`, the difference between the glued element and `xⱼ` dies in every `M_{fᵢfⱼ}`, `i ∈ t`, hence is zero. No finiteness of `ι` is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00EK](https://stacks.math.columbia.edu/tag/00EK) | `injective_pi_and_exact_of_span_range_eq_top` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Localization/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
