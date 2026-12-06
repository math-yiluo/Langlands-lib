# Universal injectivity from a projective source over a local ring

Module `StacksFrontier.RingTheory.Flat.MittagLeffler`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal `I` and a linear map `u : M → N`, `Submodule.injective_mapQ_smul_top_iff` characterizes injectivity of the induced map M/IM → N/IN by the condition that `u(x) ∈ IN` implies `x ∈ IM`.

Over a local ring `R` with maximal ideal 𝔪, if `M` is projective and `N` flat, `Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal` shows that injectivity of M/𝔪M → N/𝔪N makes `u` universally injective: `Q ⊗ u` is injective for every `R`-module `Q` in the universe of `M` and `N`, which share one universe in which `R` is small. `Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top` is the same statement with the hypothesis in membership form. The proof uses that a projective module over a local ring is free, reduces universal injectivity to the test modules `R/I`, and for a given element passes to the finite free module spanned by its basis support; the equational criterion of flatness factors the relevant map through a finite free module, where reduction modulo 𝔪 and a determinant argument give a left inverse.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05FQ](https://stacks.math.columbia.edu/tag/05FQ) | `Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top` | the hypothesis spells out injectivity of `M/𝔪M → N/𝔪N` as `u x ∈ 𝔪 • ⊤ → x ∈ 𝔪 • ⊤`, the form `Submodule.injective_mapQ_smul_top_iff` shows it to be equivalent to; the conclusion spells out universal injectivity, which `Mathlib` has no name for, as in Stacks 0AS5, 05CJ and 05CM. |
| [05FQ](https://stacks.math.columbia.edu/tag/05FQ) | `Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal` | `M/𝔪M` is `M ⧸ 𝔪 • ⊤` and the reduction of `u` is `Submodule.mapQ` along `u`, as in Stacks 0AS5 and 046Y; the conclusion spells out universal injectivity, which `Mathlib` has no name for. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIIB 1.3.2 | `exists_comp_eq_id_of_mem_maximalIdeal_smul_top` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/MittagLeffler.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
