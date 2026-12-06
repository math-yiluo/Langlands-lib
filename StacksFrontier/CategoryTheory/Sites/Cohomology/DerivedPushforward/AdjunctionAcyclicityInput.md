# From acyclic pullbacks to inversion on K-flat resolutions

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.AdjunctionAcyclicityInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`pullbackInvertsQuasiIso_isKFlat_of_acyclic_pullbackComplex` assumes degreewise pullback takes every acyclic K-flat complex of flat modules to an acyclic complex. It then proves that pullback inverts quasi-isomorphisms between complexes in that K-flat, termwise flat resolution class after passing to the derived category.

For a representative of the morphism in the homotopy category, quasi-isomorphy makes its cone acyclic. The cone lies in the same resolution class, using closure under cone triangles and termwise flatness of the biproducts. Degreewise pullback is additive, so on homotopy categories it carries the mapping-cone triangle to a distinguished triangle, whose third vertex is acyclic by the assumption; this makes the pulled-back map a quasi-isomorphism. The acyclicity-preservation input is not proved here. The module docstring also announces the adjunction `Lf^* ⊣ Rf_*` with its unit and counit identities from this input; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionAcyclicityInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfAcyclic`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfAcyclic_counit_fac`, `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunctionOfAcyclic_unit_fac`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
