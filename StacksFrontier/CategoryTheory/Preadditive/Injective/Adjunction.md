# Injective objects and exact left adjoints

Module `StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `v ⊣ u` with `u : A ⥤ B`, `v : B ⥤ A` additive functors between abelian categories. If `v` is exact, given as preservation of finite limits and finite colimits, then `v` preserves monomorphisms (`preservesMonomorphisms_of_isExact`, from preservation of finite limits) and its right adjoint `u` preserves injective objects (`preservesInjectiveObjects_of_isExact`). Under adjunction, lifting a map into the right adjoint of an injective object reduces to lifting along the image of a monomorphism, which is again a monomorphism; the proof applies Mathlib's `Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms`.

The module docstring and section headers also announce the converse implications, the transfer of functorial injective embeddings and the extension of a partially defined adjoint; none of these is in the file. The transfer of enough injectives, listed in the tables, is Mathlib's `CategoryTheory.EnoughInjectives.of_adjunction`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0160](https://stacks.math.columbia.edu/tag/0160) | `CategoryTheory.EnoughInjectives.of_adjunction` | under v.ReflectsMonomorphisms |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 0.2 | `preservesInjectiveObjects_of_isExact` |  |
| SGA | 4½ Arcata 2.3.3 | `preservesInjectiveObjects_of_isExact` | more general |
| SGA | 4 V 0.2 | `CategoryTheory.EnoughInjectives.of_adjunction` | 2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Preadditive/Injective/Adjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
