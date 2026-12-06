# Isomorphisms of bifunctors on complexes

Module `StacksFrontier.Algebra.Homology.MapBifunctorNatIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For bifunctors F and G preserving zero morphisms in both variables and valued in a preadditive category, β : F ≅ G induces `mapBifunctorHomologicalComplexNatIso` on the double complexes formed from complexes K₁, K₂ of any shapes. Its component at degrees (i,j) is β at the two terms there; naturality in each variable checks the two differentials. When both totalizations exist for the chosen total-complex shape and its index has decidable equality, `mapBifunctorNatIso` gives their isomorphism. `mapBifunctorMap_comp` gives composition of simultaneous maps, and `mapBifunctorMap_eq_map₂_comp`, assuming the total complexes of all pairs exist, identifies the simultaneous map with first applying `Functor.map₂HomologicalComplex` to the map in the first variable, then to the map in the second; it is the case of `mapBifunctorMap_comp` with two identities. The module docstring also announces the transfer of existence of total complexes along β and the identity law for `mapBifunctorMap`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/MapBifunctorNatIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 6 are kept. The 6 left out are not needed by the results for which the extract is made: `HomologicalComplex.hasMapBifunctor_of_natIso`, `HomologicalComplex.mapBifunctorMap_id`, `HomologicalComplex.mapBifunctorNatIso_hom_naturality`, `HomologicalComplex.mapBifunctorNatIso_hom_naturality_assoc`, `HomologicalComplex.ι_mapBifunctorNatIso_hom`, `HomologicalComplex.ι_mapBifunctorNatIso_hom_assoc`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
