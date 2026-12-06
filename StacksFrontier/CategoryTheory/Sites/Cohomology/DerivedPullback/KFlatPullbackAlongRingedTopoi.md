# Degreewise pullback and hypotheses for K-flat complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.KFlatPullbackAlongRingedTopoi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed topoi `f : X ⟶ Y` (all universes equal), `pullbackTopos_preservesZeroMorphisms` follows from additivity of module pullback, allowing `pullbackComplex` to apply it degreewise to integer-indexed cochain complexes.

`PullbackPreservesIsFlat` asks that pullback take flat modules to flat modules when the underlying functor is a morphism of sites. `PullbackPreservesShortExact` asks that it preserve short exact sequences whose third term is flat under that same geometric hypothesis. `CyclesIsFlat` is the condition that every cycle of an acyclic K-flat complex of flat modules is flat, for a single ringed topos whose three universes are independent. These predicates specify inputs, not their proofs or the resulting quasi-isomorphism preservation theorem. The module docstring announces that `f^*` of a K-flat complex with flat terms is K-flat with flat terms, and the steps toward it; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G7E](https://stacks.math.columbia.edu/tag/0G7E) | `pullbackTopos_preservesZeroMorphisms` | degreewise pullback |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 6 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 12 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
