# Directed limits of flat modules

Module `StacksFrontier.RingTheory.Flat.DirectLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For module systems over a ring indexed by a nonempty directed preorder with decidable equality, `directLimit_map_injective` proves that a compatible family of injective maps induces an injective map of direct limits, with directed-system identities on the target. Represent two elements at a common stage; equality of their images occurs at a later stage of the target, where injectivity gives equality in the source limit.

Over a commutative ring, `colimit_flat_of_flat` proves flatness of the direct limit of a directed system of flat modules. Tensor product commutes with the direct limit, so tensoring an injective map reduces to a map between directed limits of stagewise injective maps.

The module docstring also describes flatness over a colimit ring, the colimit module `StacksColimitRingsFlat.ColimitModule` and faithfully flat colimits of algebras; none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05UT](https://stacks.math.columbia.edu/tag/05UT) | `colimit_flat_of_flat` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.1.2 | `colimit_flat_of_flat` |  |
| EGA | 0 6.2.3 | `colimit_flat_of_flat` | constant ring system |
| EGA | 0 6.3.4 | `colimit_flat_of_flat` | partial |
| SGA | 3 V 4.1.2 | `colimit_flat_of_flat` | partial |
| SGA | 4 V 1.2 | `colimit_flat_of_flat` | special case |
| SGA | 4 VI 8.6.4 | `colimit_flat_of_flat` | special case |
| SGA | 4 XVII 5.5.1.2 | `colimit_flat_of_flat` | partial |
| SGA | 4 XVII 5.5.6.3 | `colimit_flat_of_flat` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DirectLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 3 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 20 others belong to declarations left out.
