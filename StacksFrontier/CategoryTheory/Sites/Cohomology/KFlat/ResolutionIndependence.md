# Resolution independence for a quasi-isomorphism in the left tensor factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.ResolutionIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.SheafOfModules.quasiIso_tensorComplex_map_app_of_kFlat`: on a ringed site whose morphism and ring universes agree, under the sheafification and tensor hypotheses of `Stacks.SheafOfModules.exists_kFlat_quasiIso`, a quasi-isomorphism P → Q between K-flat complexes induces a quasi-isomorphism Tot(P ⊗ F) → Tot(Q ⊗ F) for every complex F. Choose a K-flat resolution M → F (`exists_kFlat_quasiIso`) and compare the two tensor maps by the naturality square. The top map is a quasi-isomorphism because the resolving right factor is K-flat, and the vertical maps are quasi-isomorphisms because P and Q are K-flat. The remaining map is therefore a quasi-isomorphism. This is the left-slot formulation of Tag 06YT; the module docstring also announces the right-slot statement and both statements in the `HomologicalComplex.mapBifunctorMap` spelling, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YT](https://stacks.math.columbia.edu/tag/06YT) | `quasiIso_tensorComplex_map_app_of_kFlat` | left tensor factor, tensorComplex spelling |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.quasiIso_mapBifunctorMap_id_of_kFlat_left`, `Stacks.SheafOfModules.quasiIso_mapBifunctorMap_id_of_kFlat_right`, `Stacks.SheafOfModules.quasiIso_tensorComplex_obj_map_of_kFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
