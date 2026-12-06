# Cyclic subquotients and the filtration by generators

Module `StacksCore.LinearAlgebra.Span.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `M` be a left module over a ring `R`, not necessarily commutative.

- `Submodule.exists_quotient_sup_span_singleton_equiv`: for a submodule `N'` and `a ∈ M`, the quotient `(N' + R a)/N'` is linearly isomorphic to `R/I` for a left ideal `I`. The proof takes `I` to be the kernel of the surjective map `r ↦ [r • a]` and applies the first isomorphism theorem.
- For `g : Fin n → M`, `Submodule.filtrationOfFinGeneratingFamily R g i` is the span of the entries with index less than `i`. It is `⊥` at `0` and `span R (Set.range g)` at `Fin.last n` (`Submodule.filtrationOfFinGeneratingFamily_zero`, `Submodule.filtrationOfFinGeneratingFamily_last`). `Submodule.filtrationOfFinGeneratingFamily_succ` shows that the next step adjoins `R ∙ g i`, by splitting the indexing set, and `Submodule.filtrationOfFinGeneratingFamily_finite` that every term is finitely generated, since the range of `g` is finite.

The family need only generate its span, not all of `M`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/LinearAlgebra/Span/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
