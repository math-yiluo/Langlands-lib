# Compatibility of homology comparison with the cycles projection

Module `StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` preserve zero morphisms between categories with zero morphisms, and let `S` be a short complex in `C` such that `S` and `S.map F` have homology and `F` preserves the left homology of `S`. `stacks_homologyπ_comp_mapHomologyIso_hom` (with its `_assoc` form) proves the square `(S.map F).homologyπ ≫ (S.mapHomologyIso F).hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ`: projecting the cycles of `S.map F` to its homology and comparing with `F` of the homology of `S` equals comparing the cycles first and then applying `F` to the projection. Both comparison isomorphisms are read through the image under `F` of the left homology data `S.leftHomologyData`, where the square is the compatibility of that data with `F`.

The module docstring also announces the two inverted forms of the square; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ShortComplex/MapHomologyPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_homologyπ`, `CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_homologyπ_assoc`, `CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_iCycles`, `CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_iCycles_assoc`, `CategoryTheory.ShortComplex.π_comp_mapHomologyIso_inv`, `CategoryTheory.ShortComplex.π_comp_mapHomologyIso_inv_assoc`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom` is `CategoryTheory.ShortComplex.stacks_homologyπ_comp_mapHomologyIso_hom` here; `CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom_assoc` is `CategoryTheory.ShortComplex.stacks_homologyπ_comp_mapHomologyIso_hom_assoc` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
