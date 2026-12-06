# Quasi-isomorphisms detected on a covering family

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.QuasiIsomorphismLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, `R` is a sheaf of rings on a site `(C, J)`, and `J` and every slice topology `J.over V` satisfy `WEqualsLocallyBijective` for abelian groups and admit (weak) sheafification of abelian group presheaves; complexes are cochain complexes of `R`-modules indexed by ℤ.

`preservesHomology_overFunctor` shows that restriction of modules to a slice preserves homology by exactness. `isIso_overFunctor_map_homologyMap` says that if a restricted chain map is a quasi-isomorphism then the restriction of each original homology map is invertible, by the natural homology comparison.

For a family of objects satisfying `CoversTop`, `quasiIso_of_coversTop` concludes that a chain map is a quasi-isomorphism when its restriction to each member's slice is one. Indeed, invertibility of the homology maps is local for module sheaves, and its detection applies degree by degree.

The module docstring also lists, as a main result, that the degreewise restriction of a quasi-isomorphism to a slice is a quasi-isomorphism; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/QuasiIsomorphismLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.quasiIso_overFunctor_mapHomologicalComplex_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
