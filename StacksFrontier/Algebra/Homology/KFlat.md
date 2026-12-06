# K-flat complexes and change of scalars

Module `StacksFrontier.Algebra.Homology.KFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, `CochainComplex.StacksKFlat K` means that for every acyclic cochain complex M of R-modules the tensor product M ⊗ K (the total complex of the degreewise tensor product, with the Koszul signs) is acyclic. The complexes K and M are taken in `ModuleCat.{max u v} R` for `R : Type u`, with the monoidal structure on modules in that larger universe supplied by `ModuleCat.liftedModuleMonoidal` of another file of the library, and only test complexes M in that universe are quantified over.

`HomologicalComplex.Acyclic.stacks_of_iso` transfers acyclicity along an isomorphism of complexes, degree by degree. For a ring map φ : R →+* R', `CochainComplex.restrictScalars φ` applies restriction of scalars to every term and differential, without changing the underlying groups, and `CochainComplex.extendScalars φ` applies extension of scalars R' ⊗_R − in each degree.

No property of K-flat complexes is proved, and the file does not hold the statement, announced in the module docstring, that restriction of scalars preserves and reflects acyclicity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06XZ](https://stacks.math.columbia.edu/tag/06XZ) | `CochainComplex.StacksKFlat` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.3.10 | `CochainComplex.restrictScalars` |  |
| EGA | III 7.4.1 | `CochainComplex.extendScalars` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/KFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.restrictScalars_acyclic_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat` is `CochainComplex.StacksKFlat` here; `HomologicalComplex.Acyclic.of_iso` is `HomologicalComplex.Acyclic.stacks_of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
