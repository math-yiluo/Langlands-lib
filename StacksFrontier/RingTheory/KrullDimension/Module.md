# Support dimension in a short exact sequence

Module `StacksFrontier.RingTheory.KrullDimension.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.supportDim_of_exact` (proved as `Stacks.KrullDimension.SupportDimension.solution`): let R be a commutative ring and 0 → M → N → P → 0 a short exact sequence of R-modules, given by linear maps f : M → N injective and g : N → P surjective with `Function.Exact f g`. Then `Module.supportDim R N = max (Module.supportDim R M) (Module.supportDim R P)`, the support dimension being the Krull dimension of the support as an ordered set of primes, with values in `WithBot ℕ∞` (⊥ for an empty support). Neither R Noetherian nor the modules finite is assumed.

The proof rewrites Supp(N) as Supp(M) ∪ Supp(P) (`Module.support_of_exact`) and uses that supports are upper sets of primes. Private lemmas show that the Krull dimension of a union of upper sets of a preorder is the supremum of their dimensions: a chain in the union has its smallest member in one piece, and then all its members are in that piece. For arbitrary subsets this fails (the two points of a two-element chain).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B51](https://stacks.math.columbia.edu/tag/0B51) | `supportDim_of_exact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/KrullDimension/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
