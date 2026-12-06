# Global sections and cohomology of module sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site. The functor `globalSectionsFunctor` assigns to a sheaf of `R`-modules its compatible families of sections, as a module over the ring of global sections of `R`. The compatible families admit addition and scalar multiplication sectionwise (`sectionsAddCommGroup`, `sectionsModule`), and the functor is additive (`globalSectionsFunctor_additive`). For a small site with `R` and the modules in the universe of the site, `cohomologyFunctor` is its sequence of right derived functors (Tag 071H). The computation from an injective resolution is Mathlib's general one for an additive functor.

For a site with objects in `u` and morphisms in `v` and a sheaf of rings `O` in `r`, the file proves that sheaves of `O`-modules with sections in `max u v r w` form an abelian category (`moduleSheavesAbelian`), a Grothendieck abelian category (`moduleSheavesGrothendieck`) and have enough injectives (`moduleSheavesEnoughInjectives`). Abelian sheafification and the local-bijection condition hold in that universe (`site_hasSheafify_addCommGrp`, `site_wEqualsLocallyBijective_addCommGrp`). Presheaves of modules form a Grothendieck abelian category, separated by the free presheaves of modules on the lifted representables; the sheafification adjunction carries AB5 and a separator to sheaves.

The module docstring also announces cohomology for an arbitrary site, its identification with the cohomology of global sections of an injective resolution, and the universal δ-functor statement, which are not in the file. Higher direct images (Tag 071I) are not constructed: the table attributes them to Mathlib's right derived functors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [071H](https://stacks.math.columbia.edu/tag/071H) | `cohomologyFunctor` | cohomology of modules on the whole site |
| [071H](https://stacks.math.columbia.edu/tag/071H) | `CategoryTheory.InjectiveResolution.isoRightDerivedObj` | The canonical computation from a chosen injective resolution. |
| [071H](https://stacks.math.columbia.edu/tag/071H) | `CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality` | Naturality of the canonical computation, including change of resolution. |
| [071I](https://stacks.math.columbia.edu/tag/071I) | `CategoryTheory.Functor.rightDerived` | the higher direct image functors |
| [071I](https://stacks.math.columbia.edu/tag/071I) | `CategoryTheory.InjectiveResolution.isoRightDerivedObj` | computation using an injective resolution |
| [071I](https://stacks.math.columbia.edu/tag/071I) | `CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality` | naturality of the injective-resolution computation |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.2 | `cohomologyFunctor` | more general |
| EGA | 0 12.2.1 | `moduleSheavesEnoughInjectives` | partial |
| SGA | 4 II 6.9 | `moduleSheavesEnoughInjectives` | more general |
| SGA | 4 V 0.2.1 | `moduleSheavesEnoughInjectives` | special case |
| SGA | 1 XI 4.8 | `CategoryTheory.Functor.rightDerived` | more general |
| SGA | 2 VIII 1.2 | `CategoryTheory.Functor.rightDerived` |  |
| SGA | 3 I 5.2 | `CategoryTheory.Functor.rightDerived` | more general |
| SGA | 4 V 2.4.2 | `CategoryTheory.Functor.rightDerived` |  |
| SGA | 4 V 6.0 | `CategoryTheory.Functor.rightDerived` | more general |
| SGA | 4½ Arcata 1.6.5 | `CategoryTheory.Functor.rightDerived` | more general |
| SGA | 4½ Arcata 2.3.3 | `CategoryTheory.Functor.rightDerived` | more general |
| SGA | 4½ Etat_0 4.1.5 | `CategoryTheory.Functor.rightDerived` | special case |
| EGA | 0 11.4.3 | `CategoryTheory.Functor.rightDerived` | partial |
| EGA | 0 12.2.1 | `CategoryTheory.Functor.rightDerived` | more general |
| EGA | 0 13.2.4 | `CategoryTheory.Functor.rightDerived` | more general |
| EGA | 0 13.6.1 | `CategoryTheory.Functor.rightDerived` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/CohomologyOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 29 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 16 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
