# Transition maps of filtered objects

Module `StacksCore.CategoryTheory.Filtration.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` and `I` be categories and `F : Filtration X I` a filtration of an object `X`. For an index arrow `f : i ⟶ j`, `CategoryTheory.Filtration.step` is the corresponding transition FⁱX ⟶ FʲX. Its composite with the inclusion into `X` is the inclusion of FⁱX, by naturality of those inclusions (`CategoryTheory.Filtration.diagram_map_comp_ι_app` and `CategoryTheory.Filtration.step_comp_ι_app`). Since the composite is monic, the transition is monic (`CategoryTheory.Filtration.instMonoMapDiagram_stacksCore`). The transition is also the underlying arrow of the map in `MonoOver X` (`CategoryTheory.Filtration.toMonoOver_map_hom_left`), by definition.

For a morphism of filtered objects `φ : A ⟶ B`, `CategoryTheory.FilteredObject.step_natTrans_app` says that the level maps of `φ` commute with the transitions, by naturality of its transformation on filtration diagrams. No order structure on `I` is required. The module docstring also describes steps as subobjects, induced and quotient filtrations, reindexing, the adjunctions with the forgetful functor and criteria for isomorphisms; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0121](https://stacks.math.columbia.edu/tag/0121) | `CategoryTheory.Filtration` | (1) for an arbitrary index category `I`; the tag is `I := ℤᵒᵖ` |
| [0121](https://stacks.math.columbia.edu/tag/0121) | `CategoryTheory.FilteredObject` | (2) filtered objects of an arbitrary category |
| [0121](https://stacks.math.columbia.edu/tag/0121) | `CategoryTheory.FilteredObject.Hom` | (3) morphisms of filtered objects, as `φ` together with the maps `F^iA ⟶ F^iB` |
| [0121](https://stacks.math.columbia.edu/tag/0121) | `CategoryTheory.FilteredObject.instCategory` | (4) the category `Fil(𝒜)` |
| [0121](https://stacks.math.columbia.edu/tag/0121) | `CategoryTheory.FilteredObject.forget` | the forgetful functor `Fil(𝒜) ⥤ 𝒜` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Filtration/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 122 declarations of the source file 9 are kept. The 113 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
