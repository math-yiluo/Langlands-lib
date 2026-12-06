# A completed local factor at a quasi-finite prime

Module `StacksFrontier.RingTheory.AdicCompletion.QuasiFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be Noetherian, S a finite-type R-algebra, and q a prime of S lying over p such that the algebra is quasi-finite at q. Completing the local rings at their maximal ideals, the theorem `AdicCompletion.exists_isIdempotentElem_nonempty_algEquiv_prod_quotient` splits S⊗ᵣR̂ₚ as the product of Ŝ_q and the quotient of S⊗ᵣR̂ₚ by a suitable idempotent. The equivalence is one of S-algebras; `Stacks.AdicCompletion.QuasiFiniteFactor.solution` is the same statement.

The proof uses quasi-finiteness at q to find a finite R-subalgebra S′ of S and g ∈ S′ outside q such that every element of S lies in S′ after multiplication by a power of g; then the local ring of S at q is that of S′ at q′ = q ∩ S′. For S′ finite over R, the completed base change S′⊗ᵣR̂ₚ is the product of the completed local rings at the primes over p, and the idempotent of the factor at q′ cuts out the completion there. Its image in S⊗ᵣR̂ₚ cuts out Ŝ_q, because g becomes a unit in Ŝ_q. The file also proves `AdicCompletion.factor_evalₐ` (the transition maps of the tower of quotients are compatible with the projections `AdicCompletion.evalₐ`) and `AdicCompletion.nonempty_algEquiv_of_algEquiv` (adic completions are transported along an algebra isomorphism matching the ideals).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07NC](https://stacks.math.columbia.edu/tag/07NC) | `AdicCompletion.exists_isIdempotentElem_nonempty_algEquiv_prod_quotient` | The source's `B` is named here as the explicit factor `(S ⊗[R] Rₚ^∧) ⧸ (e)` of an idempotent `e`, which is what makes it an `Rₚ^∧`-algebra. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/QuasiFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
