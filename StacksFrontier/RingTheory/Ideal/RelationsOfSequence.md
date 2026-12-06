# The relation module of a finite sequence

Module `StacksFrontier.RingTheory.Ideal.RelationsOfSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.RelationsOfSequence`, let `f : Fin n → R` be a finite sequence in a commutative ring R. `relSubmodule f` is the submodule of `Fin n → R` spanned by the relations `fᵢeⱼ − fⱼeᵢ`, `relQuotient f` is the quotient M by it, and `phi f : M → R` sends the class of `eᵢ` to `fᵢ` (through `baseMap f`). `idealI f` is the ideal `I = (f₁, …, fₙ)` and `kerPhi f`, also written `K f`, is the kernel of `phi f`.

`range_phi` shows that the range of `phi f` is I. `idealI_le_annihilator_kerPhi` and its pointwise form `K_annihilated` show that I annihilates the kernel: by the relations, `fₗ • x̄ = φ(x̄) • ēₗ` in M (`smul_mk_eq_baseMap_smul_mk_e`), which vanishes when `x̄` lies in the kernel.

The module docstring also announces the exactness of `0 → K → M → I → 0` as a theorem; the file does not contain that statement.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05ED](https://stacks.math.columbia.edu/tag/05ED) | `K_annihilated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/RelationsOfSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 18 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelationsOfSequence.mem_idealI`, `Stacks.RelationsOfSequence.phi_mk_e`, `Stacks.RelationsOfSequence.short_exact`, `Stacks.RelationsOfSequence.smul_eq_zero_of_mem_idealI_of_mem_kerPhi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
