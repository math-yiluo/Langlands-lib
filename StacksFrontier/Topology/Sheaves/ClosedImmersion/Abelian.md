# Stalks of abelian sheaves pushed forward along a closed embedding

Module `StacksFrontier.Topology.Sheaves.ClosedImmersion.Abelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`closedInclusionPushforward Z X i` is Mathlib's pushforward functor `TopCat.Sheaf.pushforward` on sheaves of abelian groups (`AddCommGrpCat.{u}`) along a continuous map i : Z ⟶ X of `TopCat.{u}`; the definition makes no assumption on i.

`closedInclusion_pushforward_stalk_isZero_of_not_mem_range` proves that, when i is a closed embedding, the stalk of i_*𝒜 at a point x of X outside the image of i is zero, for every sheaf 𝒜 on Z. The stalk is terminal by `ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange` of `StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward`, and a terminal object of `AddCommGrpCat` is a zero object.

The module docstring, after Tag 00AG, also announces that i_* is fully faithful and that its essential image consists of sheaves with vanishing stalks off the image of i; the file proves neither. The table below gives the places in EGA and SGA for the vanishing of the stalks.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.4.6 | `closedInclusion_pushforward_stalk_isZero_of_not_mem_range` | (F) |
| EGA | 0 4.2.5 | `closedInclusion_pushforward_stalk_isZero_of_not_mem_range` | Ψ_*M is zero outside X |
| EGA | IV 21.9.1 | `closedInclusion_pushforward_stalk_isZero_of_not_mem_range` | special case |
| SGA | 6 IX 1.1 | `closedInclusion_pushforward_stalk_isZero_of_not_mem_range` | Support clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/ClosedImmersion/Abelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `closedInclusionPushforwardFullyFaithful`, `closedInclusion_pushforward_essImage_stalk_isZero`, `closedInclusion_pushforward_faithful`, `closedInclusion_pushforward_full`, `stalk_iso_of_sheaf_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
