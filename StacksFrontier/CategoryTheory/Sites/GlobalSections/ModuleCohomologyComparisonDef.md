# The universal delta-functor cohomology comparison

Module `StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `B` and `A` be abelian categories with `Ext` and injective resolutions, `B` with enough injectives, `F : B ⥤ A` additive and exact, and `G : A ⥤ Ab` additive and left exact. Suppose given a corepresentation `α` of `G` by `X`, an object `Y` with `β : Hom(Y, -) ≅ Hom(X, F -)`, and the hypothesis `h` that `Ext^{n+1}(X, F I) = 0` for every injective `I` and every `n`. Then `comparisonDeltaIso` is an isomorphism of δ-functors from the right-derived functors of `F ⋙ G`, corepresented by `Y` through `compCorepresentation`, to the functors `F ⋙ G.rightDerived n`, and `comparisonIso` is its component `(F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n`.

`extFunctorObjIsoRightDerived` identifies `Ext^n(X, -)` with `G.rightDerived n` for a corepresented left exact `G`, by separate constructions in degree zero and in positive degree. `selfDerivedDeltaFunctor` and `derivedDeltaFunctor` transport the δ-functor structure of `Ext` along it; the first is universal because positive `Ext` into an injective vanishes, the second by `h` (`selfDerivedDeltaFunctor_isUniversal`, `derivedDeltaFunctor_isUniversal`). Universality extends `degreeZeroIso`, the canonical degree-zero isomorphism coming from left exactness, to `comparisonDeltaIso`. For a sheaf of rings `R` on a small site, `globalSectionsComparisonIso` and `sectionsComparisonIso` apply this to `SheafOfModules.toSheaf R` followed by global sections or by sections over an object `U`. They are isomorphisms of functors of the module sheaf; nothing in the file relates them for different `U`.

The file proves no statement about the degree-zero component of `comparisonIso` or about its naturality. The module docstring announces these, together with a uniqueness characterization, a description on injective resolutions and the recovery of the existence form, none of which is in the file.

References: Stacks Tags [03FD](https://stacks.math.columbia.edu/tag/03FD) and [010U](https://stacks.math.columbia.edu/tag/010U).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.1 | `selfDerivedDeltaFunctor` | more general |
| EGA | 0 12.1.1 | `selfDerivedDeltaFunctor_isUniversal` | more general |
| SGA | 4 V 2.1.1 | `derivedDeltaFunctor` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 14 are kept. The 35 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 10 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
