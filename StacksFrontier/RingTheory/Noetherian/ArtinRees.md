# Local vanishing of the Krull intersection

Module `StacksFrontier.RingTheory.Noetherian.ArtinRees`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`krullIntersection M I` is the intersection of the submodules `IⁿM`. If `M` is finite over a Noetherian ring and `p` is a prime containing `I`, `exists_notMem_localized_krullIntersection_eq_bot` finds an element outside `p` whose inversion kills the intersection. The intersection `N` satisfies `N ⊆ I·N`, so Nakayama's lemma gives `r` with `r − 1 ∈ I` and `r·N = 0`; as `I ⊆ p`, `r ∉ p`, and `r` is the element sought. The module docstring also announces the Artin–Rees lemma, its form for a map of finite modules and the vanishing of the intersection when `I` lies in the Jacobson radical; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00IQ](https://stacks.math.columbia.edu/tag/00IQ) | `exists_notMem_localized_krullIntersection_eq_bot` |  |
| [00IP](https://stacks.math.columbia.edu/tag/00IP) | `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing` | Krull's intersection theorem for a finite module over a Noetherian local ring |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 7.4.2 | `exists_notMem_localized_krullIntersection_eq_bot` | more general |
| SGA | 3 VIB 6.5.3 | `exists_notMem_localized_krullIntersection_eq_bot` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Noetherian/ArtinRees.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `artin_rees`, `comap_smul_top_eq_ker_sup_smul_comap`, `exists_comap_smul_eq_and_range_inf_le`, `krullIntersection_eq_bot_of_le_jacobson`, `map_smul_comap_smul_top`, `range_inf_smul_top_le_map_smul_top`, `smul_comap_le_comap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
