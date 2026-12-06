# Finite generation and surjectivity of tensor comparison maps

Module `StacksFrontier.RingTheory.Module.Finiteness.TensorProductPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.Finite.tfae_piRightHom_surjective` (Stacks 059J), a restatement of `Stacks.Module.FinitenessViaProducts.solution`: let `R : Type u` be a commutative ring and `M : Type v` an `R`-module. The following are equivalent:

1. `M` is finitely generated;
2. for every family `(Q α)_{α ∈ A}` of `R`-modules in `Type v`, the canonical map `M ⊗[R] ∏_α Q α → ∏_α (M ⊗[R] Q α)` is surjective;
3. the same for constant families `Q^A`;
4. for every `A : Type v`, the map `M ⊗[R] R^A → M^A` is surjective.

For (1) ⇒ (2), a finite generating family `x` lets every element of `M ⊗ Q α` be written as `∑ᵢ xᵢ ⊗ qᵢ` with the same `x`, and collecting the `qᵢ` over `α` gives a preimage. For the converse, item 3 is tested on `Q = R ∙ 1 ⊆ End_R(M)`, the scalars as they act on `M`, with the private evaluation map `homEval : M ⊗ Q → M`: the tuple indexed by all elements of `M` must come from finitely many pure tensors, whose first factors then generate `M`. Item 4 is item 3 for `Q = R`, read through `M ⊗ R ≅ M`. No smallness hypothesis on `R` is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059J](https://stacks.math.columbia.edu/tag/059J) | `Module.Finite.tfae_piRightHom_surjective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 IIIB 5.0 | `homEval` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Finiteness/TensorProductPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
