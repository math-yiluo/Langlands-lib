# Constructible sets as unions of differences of retrocompact opens

Module `StacksFrontier.Topology.Constructible.InConstructible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X, `IsConstructibleSet E` says that E is a finite union ⋃ᵢ Uᵢ ∩ Vᵢᶜ, indexed by `Fin n`, where every Uᵢ and Vᵢ is open and retrocompact in X. No hypothesis on X is made.

`isConstructible_inter_compl` shows that U ∩ Vᶜ is constructible in the sense of Mathlib's `Topology.IsConstructible` when U and V are open and retrocompact: both are constructible, and constructible sets are closed under differences. `isConstructible_iUnion_inter_compl` extends this to finite unions, and `isConstructible_of_isConstructibleSet` concludes that every `IsConstructibleSet` is `IsConstructible`. `IsConstructibleSet.union` shows that the notion is closed under binary unions, by concatenating the two families with `Fin.append`.

The module docstring announces the converse comparison with Mathlib's notion and the theorem that a constructible subset of a constructible subspace of a space with a basis of quasi-compact opens is constructible in X; the file proves neither, and its sections on subspaces and images are empty.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.1.1 | `IsConstructibleSet` |  |
| EGA | IV 8.3.9 | `IsConstructibleSet` |  |
| SGA | 3 VIB 3.7 | `IsConstructibleSet` |  |
| EGA | 0 9.1.3 | `isConstructible_iUnion_inter_compl` | sufficiency |
| SGA | 3 VIB 3.7 | `isConstructible_iUnion_inter_compl` | (ii) |
| EGA | 0 9.1.3 | `isConstructible_of_isConstructibleSet` | sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Constructible/InConstructible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 5 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
