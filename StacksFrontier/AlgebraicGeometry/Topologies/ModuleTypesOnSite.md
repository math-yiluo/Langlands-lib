# Sectionwise finite type on a ringed site

Module `StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PresheafOfModules.Generates` says that given finitely many sections over U, every section over an object mapping to U can be written on a covering sieve as a linear combination of their restrictions. `PresheafOfModules.IsFiniteType` asks for finite families with this property on objects covering the site.

`sectionOver` regards a section on U as a compatible global family on the slice over U. `generatingSectionsOfGenerates` turns a generating family into Mathlib's generating sections there: the map from a finite free sheaf is locally surjective by the linear-combination condition, hence epic. For a sheaf of modules with ring and module sections in the same universe, `isFiniteType_of_presheaf_isFiniteType` bundles these families into Mathlib's finite-type instance. It assumes weak sheafification of abelian presheaves and the characterization of its inverted maps as locally bijective, on every slice. No finite-presentation or coherence implication is needed for this direction.

The module docstring also announces the other local conditions of Tag 03DL (local freeness, local generation, finite presentation on the site, coherence) and results on them, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DL](https://stacks.math.columbia.edu/tag/03DL) | `SheafOfModules.IsFiniteType` | finite_type |
| [03DL](https://stacks.math.columbia.edu/tag/03DL) | `SheafOfModules.IsFinitePresentation` | finite_presentation |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.8 | `IsFiniteType` | special case |
| SGA | 6 I 1.3 | `SheafOfModules.IsFiniteType` |  |
| EGA | 0 5.2.1 | `SheafOfModules.IsFiniteType` |  |
| SGA | 4 VI 5.6 | `SheafOfModules.IsFinitePresentation` | special case |
| SGA | 6 II 2.4.3 | `SheafOfModules.IsFinitePresentation` |  |
| EGA | 0 5.2.5 | `SheafOfModules.IsFinitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/ModuleTypesOnSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 7 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
