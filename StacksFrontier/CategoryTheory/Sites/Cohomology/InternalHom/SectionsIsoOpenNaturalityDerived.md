# Reading homology maps on cocycle representatives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SectionsIsoOpenNaturalityDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All results are about Hom complexes of cochain complexes K, M in a preadditive category. `homologyAddEquiv_homologyπ` identifies the homology class of a cycle in the Hom complex Hom^•(K, M) with the cohomology class of its corresponding cocycle. For a chain map ψ : S ⟶ Hom^•(K, M) from a complex of abelian groups, `cocycleOfCycle` takes a cycle of S to the cocycle given by its image. `cocycleOfCycle_coe` computes its underlying cochain, and `homologyAddEquiv_homologyMap` gives the corresponding class under the induced homology map, by naturality of the cycle inclusion and homology projection.

`Cocycle.equivHomShift_symm_comp_shiftFunctorZero` checks that the map K ⟶ M[0] associated to a degree-zero cocycle becomes its usual chain map K ⟶ M (`Cocycle.homOf`) after removing the zero shift.

The module docstring announces the compatibility of the local identification of Tag 0A94 with restriction along an arrow of the site, with the restriction maps it uses; none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SectionsIsoOpenNaturalityDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 7 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
