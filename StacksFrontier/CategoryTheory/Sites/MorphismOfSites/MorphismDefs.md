# Morphisms of sites defined by a sheaf adjunction

Module `StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsMorphismOfSites F J K` is a predicate on a functor `F : C ⥤ D` between categories with Grothendieck topologies `J` and `K`. It includes `F.IsContinuous J K` and requires that the resulting direct image from `K`-sheaves to `J`-sheaves admit a left adjoint preserving finite limits. The adjunction concerns set-valued sheaves at a common value universe, independent of the site universes. The definition records existence of such a left adjoint; it does not choose one. The composition result announced in the docstring (Stacks Project, Tag 03CB) is not stated here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.9.1 | `IsMorphismOfSites` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/MorphismOfSites/MorphismDefs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `isMorphismOfSites_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
