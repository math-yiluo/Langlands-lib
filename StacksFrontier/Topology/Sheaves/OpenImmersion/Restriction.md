# Open subspace of a ringed space

Module `StacksFrontier.Topology.Sheaves.OpenImmersion.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one definition. For a space X sheafed in commutative rings (Mathlib's `SheafedSpace CommRingCat`) and an open subset U of X, `openSubspace X U` is the open subspace (U, 𝒪_X|_U): Mathlib's `SheafedSpace.restrict` along the open embedding of U, whose carrier is U with the subspace topology. This is case (3) of Tag 00A1.

The module docstring announces all four restrictions of Tag 00A1 (of presheaves, of sheaves, of ringed spaces and of presheaves of modules) and their comparisons; only the ringed-space case is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00A1](https://stacks.math.columbia.edu/tag/00A1) | `openSubspace` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.2 | `openSubspace` | special case |
| SGA | 2 I 1.7 | `openSubspace` | special case |
| SGA | 4 IV 14.1 | `openSubspace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/OpenImmersion/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `local_restrictSheaf`, `openSubspace_carrier`, `restrictPresheaf`, `restrictPresheafOfModules`, `restrictPresheafOfModules_presheaf_iso`, `restrictPresheaf_obj`, `restrictSheaf_presheaf_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 12 others belong to declarations left out.
