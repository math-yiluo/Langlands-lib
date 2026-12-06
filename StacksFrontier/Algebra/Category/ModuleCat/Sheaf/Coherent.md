# Coherent and finite-type sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

For a sheaf of rings R on a topological space, `Stacks.SheafOfModules.IsCoherent` requires that M be of finite type and that, over every open U, the kernel of every map from a finite free sheaf to M|_U be of finite type. `coherentModules` is the resulting property of objects. A finite-type subsheaf of a coherent module is coherent (`isCoherent_of_mono`): restriction preserves monomorphisms (`over_mono`), so a map into the subsheaf and its composite into the ambient sheaf have isomorphic kernels. Zero modules are coherent (`isCoherent_of_isZero`), and the property is invariant under isomorphism.

For sheaves of modules on a site with binary products, `over_epi` shows that restriction to an object preserves epimorphisms, using colimit preservation. Given weak sheafification of abelian presheaves on each slice, inverting precisely the locally bijective maps, `isFiniteType_of_epi'` pushes finite local generators through an epimorphism. The same criterion gives invariance of finite type under isomorphism (`isFiniteType_of_iso`).

With binary products, weak sheafification of abelian presheaves on the site, sheafification on its slices, and the local-bijectivity characterization on each, `isFiniteType_free` shows that a finite free sheaf is of finite type by its standard generating sections. With sheafification and the local-bijectivity characterization on all slices and iterated slices, `isFiniteType_of_coversTop` proves that finite type can be checked on a family covering the terminal sheaf. The construction `bindLocalGeneratorsData` composes covering families and transports generators through the equivalence of the iterated slice with the corresponding single slice.

## Watch for

The site, rings and modules here use a common universe; R need not be commutative. The coherence predicate is defined for the site of opens of a space, not for an arbitrary ringed site. The module docstring also names the full subcategory `Stacks.SheafOfModules.CoherentModules`; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BV](https://stacks.math.columbia.edu/tag/01BV) | `IsCoherent` | the coherence predicate |
| [01BY](https://stacks.math.columbia.edu/tag/01BY) | `isCoherent_of_mono` | (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.5.5 | `freeGeneratingSections` |  |
| EGA | 0 5.3.7 | `IsCoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Coherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 25 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.CoherentModules`, `Stacks.SheafOfModules.instIsCoherentObjSheafOfModulesOpensCoherentModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
