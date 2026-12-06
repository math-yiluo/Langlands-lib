# Universal exactness and splitting of module sequences

Module `StacksFrontier.RingTheory.UniversallyExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A short exact sequence of modules over a commutative ring R is universally exact when it stays exact after tensoring with every module. The file characterizes this condition and shows how it gives a splitting when the cokernel is finitely presented.

## Equivalent conditions

`Function.Exact.universallyExact_tfae` uses `Stacks.RingTheory.UniversalExactTFAE.solution` to give six equivalent conditions for 0 → M₁ → M₂ → M₃ → 0, with maps f₁ and f₂.

1. The map f₁ remains injective after tensoring with each module Q.
2. The tensored sequence is short exact for every finitely presented Q.
3. Every finite system of R-linear equations with constants in M₁ that has a solution in M₂ has a solution in M₁.
4. If α : Rⁿ → Rᵐ, β : Rⁿ → M₁ and γ : Rᵐ → M₂ satisfy f₁ ∘ β = γ ∘ α, there exists δ : Rᵐ → M₁ with δ ∘ α = β.
5. Every map from a finitely presented module P to M₃ lifts along f₂.
6. The sequence is a directed colimit of split exact sequences with finitely presented cokernels and isomorphisms from each left term to M₁ in the colimit cocone.

`Function.Exact.split_iff_forall_rTensor_injective` assumes additionally that M₃ is finitely presented. Then f₂ admits a linear section exactly when f₁ is universally injective.

Matrix cokernels translate finite systems into vanishing of tensor classes, while the colimit argument pulls back along finitely presented modules mapping to M₃ and solves each finite system using the retraction at a split stage. For the splitting criterion, lifting the identity of M₃ gives a section and tensoring a retraction of f₁ gives a left inverse in the reverse direction.

Both theorems take exactness, injectivity of f₁ and surjectivity of f₂ as hypotheses. The sequence and the test modules lie in one universe v with `Small.{v} R`. The colimit is indexed by a nonempty directed preorder in that universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [058K](https://stacks.math.columbia.edu/tag/058K) | `Function.Exact.universallyExact_tfae` | Items (1)-(6), in the source's order, as a `List.TFAE`. |
| [058L](https://stacks.math.columbia.edu/tag/058L) | `Function.Exact.split_iff_forall_rTensor_injective` | Exactness is hypothesised; splitness is the existence of a section of `f₂`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.6.6 | `rTensor_injective_of_comp_eq_id` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/UniversallyExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 73 declarations of the source file 72 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.UniversalExactTFAE.stageLeg_mk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
