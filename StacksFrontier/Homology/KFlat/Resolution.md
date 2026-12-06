# K-flat resolutions and representatives of derived objects

Module `StacksFrontier.Homology.KFlat.Resolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every cochain complex of modules over a commutative ring receives a termwise surjective quasi-isomorphism from a K-flat complex with flat terms. The theorem `exists_kFlat_resolution` resolves successive upper truncations by bounded-above projective complexes, then takes the sequential colimit. Exactness of filtered colimits preserves the relevant cohomology and flatness, and the filtered-colimit criterion gives K-flatness.

Flatness of the terms of the colimit is `flat_colimit`, a sequential colimit of flat modules being flat. It follows by applying the derived localization that every derived object has a K-flat representative (`exists_kFlat_representative`). The module docstring also announces the factorization of a morphism out of a K-flat complex up to homotopy (Stacks 0G6M); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Y4](https://stacks.math.columbia.edu/tag/06Y4) | `exists_kFlat_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Resolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `CochainComplex.KFlat.exists_factorization_of_quasiIso_toMappingCone`, `CochainComplex.KFlat.exists_kFlat_factorization_up_to_homotopy`, `CochainComplex.KFlat.flat_prod`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CochainComplex.KFlat.exists_kFlat_representative` is `CochainComplex.StacksKFlat.exists_kFlat_representative` here; `CochainComplex.KFlat.exists_kFlat_resolution` is `CochainComplex.StacksKFlat.exists_kFlat_resolution` here; `CochainComplex.KFlat.flat_colimit` is `CochainComplex.StacksKFlat.flat_colimit` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
