# Tail recursion for module dévissage

Module `StacksFrontier.RingTheory.Flat.DevissageTail`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.nonempty_linearEquiv_directSum_of_exact_chain` considers a finite chain of short exact sequences `0 → Gᵢ → Pᵢ → Pᵢ₊₁ → 0` (`i < k`) of modules over a commutative ring `R`, ending with an isomorphism `Gₖ ≅ Pₖ`. If every `Gᵢ` is projective, then `P₀ ≅ ⨁ᵢ Gᵢ`. The induction on `k` applies the statement to the chain starting at `P₁`; then `P₁ ≅ ⨁ᵢ Gᵢ₊₁` is projective, so the first sequence splits. It is projectivity of the quotient, not merely that of `G₀`, that splits each sequence.

For a complete dévissage with injective stage maps `αᵢ` and `R`-projective lower algebras `Bᵢ`, `Module.CompleteDevissage.nonempty_linearEquiv_directSum` applies this to `Gᵢ = Fin rᵢ →₀ Bᵢ`, giving `N ≅ ⨁ᵢ (Fin rᵢ →₀ Bᵢ)` over `R`; `Module.isScalarTower_compHom` makes the restricted actions compatible. Assuming instead only that `S` is finitely presented over `R` and the stage maps are injective, `Module.CompleteDevissage.finitePresentation_of_injective_alpha` propagates finite presentation from the last stage, where `α` is bijective, backwards, using the comparisons of finite presentation along the finite maps `Bᵢ → Aᵢ` and closure under extensions. It does not need projectivity of the lower algebras. See [Stacks 05I4](https://stacks.math.columbia.edu/tag/05I4).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DevissageTail.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
