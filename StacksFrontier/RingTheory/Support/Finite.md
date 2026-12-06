# Support, finite length, and power annihilation

Module `StacksFrontier.RingTheory.Support.Finite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative Noetherian ring and `M` a finite `A`-module. `support_eq_support_union_zeroLocus`: if `N₁ ≤ N₂` are submodules with `N₂/N₁ ≅ A/𝔭` for a prime `𝔭`, then `Supp(N₂) = Supp(N₁) ∪ V(𝔭)`, by the support formula for a short exact sequence. `support_toFun_eq_iUnion_zeroLocus` iterates this along a prime filtration starting from zero: the support of the `m`-th submodule is the union of the `V(𝔭ᵢ)` over the steps below `m`.

`support_point` (Stacks 00L5): over a Noetherian local ring, a nonzero finite module has support exactly the closed point if and only if it has finite length. `support_of_isFiniteLength` inducts on finite length: a simple module has support the closed point (`support_eq_closedPoint_of_isSimpleModule`, using `zeroLocus_maximalIdeal`, `V(𝔪) = {𝔪}`), and the support is nonempty because the module is nonzero. `isFiniteLength_of_support` takes a prime filtration; each of its primes lies in the support, hence is the maximal ideal, so every factor is simple (`isSimpleModule_of_equiv_quotientPrime`). The nonzero hypothesis is needed, since the zero module has empty support.

`main_theorem_00l6` (Stacks 00L6): for a Noetherian ring `R`, an ideal `I` and a finite `R`-module `M`, some `Iⁿ` annihilates `M` (`Iⁿ • ⊤ = ⊥`) if and only if `Supp(M) ⊆ V(I)`. Since the support is `V(Ann M)`, the inclusion says `I ⊆ √(Ann M)`, and finite generation of `I` gives one common exponent.

The first module docstring announces `Supp(M) = ⋃ᵢ V(𝔭ᵢ)` for the whole module; the file states it for each submodule of the filtration.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00L5](https://stacks.math.columbia.edu/tag/00L5) | `support_point` |  |
| [00L6](https://stacks.math.columbia.edu/tag/00L6) | `main_theorem_00l6` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.1.7 | `zeroLocus_maximalIdeal` | special case |
| EGA | I 2.4.1 | `zeroLocus_maximalIdeal` | partial |
| EGA | I 2.4.5 | `zeroLocus_maximalIdeal` | more general |
| EGA | II 7.1.5 | `zeroLocus_maximalIdeal` | a is closed |
| EGA | 0 16.1.10 | `support_of_isFiniteLength` | special case |
| EGA | IV 4.7.7 | `support_of_isFiniteLength` | partial |
| EGA | 0 16.1.10 | `isFiniteLength_of_support` | special case |
| EGA | IV 4.7.7 | `isFiniteLength_of_support` | partial |
| SGA | 6 X 1.1.2 | `isFiniteLength_of_support` | special case |
| EGA | 0 16.1.10 | `support_point` | local ring case |
| EGA | IV 4.7.7 | `support_point` | special case |
| SGA | 6 X 1.1.2 | `support_point` | special case |
| EGA | I 9.3.4 | `main_theorem_00l6` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Support/Finite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `isFiniteLength_of_support_subset`, `mem_support_of_isQuotientEquivQuotientPrime_series`, `support_eq_iUnion_zeroLocus`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
