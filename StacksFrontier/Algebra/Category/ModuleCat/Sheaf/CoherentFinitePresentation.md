# Coherent sheaves of modules are of finite presentation

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on the opens of a space `X`. The class `SheafOfModules.IsCoherent M` requires finite type of `M` and finite type of the kernel of every morphism `free I → M|U` for every open `U` and finite index type `I`. This is distinct from the class `Stacks.SheafOfModules.IsCoherent`.

The theorem `isFinitePresentation_of_isCoherent` gives finite presentation of a coherent module sheaf. First choose finitely many generating sections on each member of an open cover. Coherence says that the kernel of the associated map from a finite free sheaf is of finite type. On a refinement choose finite generators of the kernel as relations: `overPresentation` transports the generating epimorphism and its kernel through restriction. The theorem `bind_isFinitePresentation` then glues the finite presentation data.

The theorem `isQuasicoherent_of_isFinitePresentation` uses Mathlib's instance that finite presentation implies quasi-coherence; `isQuasicoherent_of_isCoherent` composes these implications. The rings need not be commutative; the space, ring sections, module sections and free index types in the main statements use one universe. The presentation and gluing helpers are for arbitrary sites with sheafification of abelian groups and identification of weak equivalences with locally bijective maps on the required slices and iterated slices.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BW](https://stacks.math.columbia.edu/tag/01BW) | `isFinitePresentation_of_isCoherent` | (1) |
| [01BW](https://stacks.math.columbia.edu/tag/01BW) | `isQuasicoherent_of_isFinitePresentation` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.2.5 | `Presentation.IsFinite.map` | special case |
| EGA | 0 5.3.1 | `SheafOfModules.IsCoherent` |  |
| EGA | 0 5.3.7 | `SheafOfModules.IsCoherent` |  |
| SGA | 6 IV 2.1 | `SheafOfModules.IsCoherent` | special case |
| EGA | 0 5.3.2 | `isFinitePresentation_of_isCoherent` | first assertion |
| SGA | 6 I 3.5 | `isFinitePresentation_of_isCoherent` | a) (ii)⇒(i) |
| EGA | 0 5.2.5 | `isQuasicoherent_of_isFinitePresentation` | fin. pres. ⇒ quasi-coh. |
| EGA | I 1.5.1 | `isQuasicoherent_of_isCoherent` | a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `IsCoherent.toIsFiniteType`, `associatedMap_eq`, `coversTop_comp_of_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
