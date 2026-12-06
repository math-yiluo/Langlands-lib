# Finite length from annihilation by a maximal-ideal power

Module `StacksFrontier.RingTheory.Length.Finiteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and m a maximal ideal.

- `length_lt_top_of_pow_smul_eq_bot`: if m is finitely generated, M is a finite R-module and m ^ n • ⊤ = ⊥ in M for some n, then `Module.length R M < ⊤`. It restates `length_lt_top_of_pow_smul_top`, which is proved by induction on n along 0 → m • M → M → M ⧸ m • M → 0 and additivity of length; m • M is finite because m is finitely generated.
- `length_lt_top_of_isMaximal_smul_top_eq_bot`: a finite module killed by m has finite length, being a finite-dimensional vector space over R ⧸ m with the same submodule lattice.
- `submoduleOrderIsoOfScalarTower`: for compatible R- and (R ⧸ m)-module structures on M, the two submodule lattices are order-isomorphic.
- `smul_top_quotient_eq_bot`: m kills M ⧸ (m • ⊤).

The first module docstring announces the converse (a finite-length module over a local ring is killed by a power of m); it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00J0](https://stacks.math.columbia.edu/tag/00J0) | `length_lt_top_of_pow_smul_eq_bot` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.2.1 | `length_lt_top_of_isMaximal_smul_top_eq_bot` | finite length of M/mM |
| EGA | 0 16.1.10 | `length_lt_top_of_pow_smul_top` | special case |
| EGA | 0 16.2.1 | `length_lt_top_of_pow_smul_top` | finite length of M/q^nM |
| SGA | 6 X 1.1.2 | `length_lt_top_of_pow_smul_top` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Length/Finiteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `exists_pow_maximalIdeal_smul_eq_bot_of_isFiniteLength`, `exists_pow_maximalIdeal_smul_eq_bot_of_length_lt_top`, `length_eq_top_of_forall_pow_maximalIdeal_smul_ne_bot`, `max_smul_simple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
