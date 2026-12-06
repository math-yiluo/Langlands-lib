# Left global dimension

Module `StacksFrontier.RingTheory.GlobalDimension.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R`, `ringGlobalDimension R` is the supremum `⨆ M, projectiveDimension M` over the left `R`-modules `M : ModuleCat.{u} R` in the universe of `R`, an element of `WithBot ℕ∞`; it is an `abbrev`. It is `≤ n` exactly when every such module has projective dimension at most `n`, and `R` has finite global dimension exactly when it is not `⊤`. It is `⊥` for the zero ring. The definition does not assume commutativity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00O6](https://stacks.math.columbia.edu/tag/00O6) | `ringGlobalDimension` | The global dimension is the supremum `⨆ M, projectiveDimension M` over the `R`-modules in `R`'s own universe; `R` has finite global dimension iff this is `≠ ⊤`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GlobalDimension/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
