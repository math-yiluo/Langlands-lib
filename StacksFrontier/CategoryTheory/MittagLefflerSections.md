# Compatible sections of Mittag-Leffler towers

Module `StacksFrontier.CategoryTheory.MittagLefflerSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`nonempty_sections_of_isMittagLeffler`: a functor `E : ℕᵒᵖ ⥤ Type u` that satisfies Mathlib's Mittag-Leffler condition `IsMittagLeffler` (the images in each fixed term eventually stabilize) and has nonempty terms has a nonempty set of sections. The proof replaces the terms by their eventual images, which are nonempty and have surjective successor transitions. The resulting inverse limit has a point, and the equivalence of sections with those of the original tower gives the result.

The module docstring also announces three criteria for the Mittag-Leffler condition and an application to isomorphisms of towers; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/MittagLefflerSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.DescendsIsos`, `CategoryTheory.Functor.DescendsIsos.unique`, `CategoryTheory.Functor.IsMittagLeffler.comp_type`, `CategoryTheory.Functor.epi_map_of_epi_succ`, `CategoryTheory.Functor.isMittagLeffler_of_pretransitive`, `CategoryTheory.Functor.isMittagLeffler_of_surjective_natTrans`, `CategoryTheory.Functor.isoTower`, `CategoryTheory.Functor.isoTower_map_apply`, `CategoryTheory.Functor.nonempty_natIso_of_isMittagLeffler_isoTower`, `CategoryTheory.Functor.nonempty_sections_of_pretransitive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
