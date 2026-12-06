# Annihilators under flat base change

Module `StacksFrontier.RingTheory.Ideal.Annihilator.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a flat R-algebra and M an R-module.

- `ann_extension_eq_ann_baseChange_elem`: for `m ∈ M`, the extension to S of the annihilator `Ann_R(m)` (`Ideal.torsionOf R M m`) is the annihilator of `1 ⊗ m` in `S ⊗[R] M`. The proof tensors the exact sequence `0 → ker f → R → M`, with `f(r) = r • m`, with S.
- `ann_extension_eq_ann_baseChange_module`: if M is finite, the extension of `Module.annihilator R M` is `Module.annihilator S (S ⊗[R] M)`. The proof picks generators `s₁, …, sₙ`, writes both annihilators as the intersections of the annihilators of the `sᵢ` and of the `1 ⊗ sᵢ` (`annihilator_eq_iInf_torsionOf`, `span_baseChange_gens_eq_top`), and applies the element case.
- `map_inf_of_flat` and `Ideal.stacks_map_iInf_of_flat`: extension along a flat map commutes with binary and finite intersections of ideals; the binary case tensors `0 → I ∩ J → R → R/I × R/J` with S.

Without flatness, `map_rid_range_baseChange` and `mem_map_iff_tmul` identify the extended ideal `I S` with the image of `S ⊗[R] I` in `S ⊗[R] R = S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07T8](https://stacks.math.columbia.edu/tag/07T8) | `ann_extension_eq_ann_baseChange_elem` |  |
| [07T8](https://stacks.math.columbia.edu/tag/07T8) | `ann_extension_eq_ann_baseChange_module` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.7.4 | `annihilator_eq_iInf_torsionOf` |  |
| EGA | 0 1.0.3 | `map_rid_range_baseChange` | special case |
| EGA | IV 11.3.4 | `map_rid_range_baseChange` | (iv) |
| EGA | 0 1.0.3 | `mem_map_iff_tmul` | special case |
| EGA | 0 4.3.5 | `mem_map_iff_tmul` | special case |
| SGA | 3 III 0.1.4 | `mem_map_iff_tmul` | special case |
| EGA | 0 6.1.3 | `map_inf_of_flat` | special case |
| EGA | 0 6.1.3 | `Ideal.stacks_map_iInf_of_flat` | special case |
| EGA | IV 2.1.11 | `ann_extension_eq_ann_baseChange_module` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ideal/Annihilator/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `map_annihilator_span_singleton_of_flat`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Ideal.map_iInf_of_flat` is `Ideal.stacks_map_iInf_of_flat` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
