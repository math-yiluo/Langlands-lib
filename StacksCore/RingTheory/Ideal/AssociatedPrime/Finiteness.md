# Filtrations of finite modules with cyclic quotients

Module `StacksCore.RingTheory.Ideal.AssociatedPrime.Finiteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a ring, not necessarily commutative. For submodules of a left `R`-module, `Submodule.IsQuotientEquivQuotientCyclic N₁ N₂` means `N₁ ≤ N₂` and `N₂/N₁ ≃ₗ[R] R/I` for some left ideal `I`.

`Submodule.exists_relSeries_isQuotientEquivQuotientCyclic_of_family` gives a finite filtration from zero to the span of a finite family, with finitely generated terms and cyclic successive quotients. It adds one generator at a time, using `Submodule.isQuotientEquivQuotientCyclic_sup_span_singleton` to obtain cyclicity. Taking a finite generating family for `M` gives `Module.Finite.exists_relSeries_isQuotientEquivQuotientCyclic`, with last term `M`.

The steps need not be strict, and the quotients need not be simple. No Noetherian hypothesis is imposed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00KZ](https://stacks.math.columbia.edu/tag/00KZ) | `Module.Finite.exists_relSeries_isQuotientEquivQuotientCyclic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Ideal/AssociatedPrime/Finiteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
