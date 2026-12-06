# Smoothness at a point and formal smoothness of the stalk map

Module `StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `IsSquareZeroSurjection` requires a surjection between local rings whose kernel squares to zero. The predicate `IsSmallExtension` instead requires local Artinian rings and a kernel of length one over the source. A length-one kernel is annihilated by the source maximal ideal; since the kernel is contained in that ideal, `IsSmallExtension.isSquareZeroSurjection` gives the square-zero condition.

The predicate `SmoothAt` means that f restricts to a smooth morphism on some open neighbourhood of x in its source. The theorem `SmoothAt.formallySmooth_stalkMap` gives formal smoothness of `𝒪_{S,f(x)} → 𝒪_{X,x}` by comparing stalk maps under the open restriction. Conversely, for f locally of finite type and S locally Noetherian, `formallySmooth_stalkMap_smoothAt` obtains local finite presentation, places x in the open smooth locus, and restricts f to that locus. The finite-type and Noetherian assumptions are used in this direction only. A smooth morphism is smooth at every point (`smoothAt_of_smooth`).

The module docstring states the infinitesimal lifting criterion, the equivalence of smoothness at x with lifting properties against square-zero surjections, small extensions and residually trivial small extensions; that equivalence is not in the file, which proves only the two implications above between smoothness at x and formal smoothness of the stalk map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02HS](https://stacks.math.columbia.edu/tag/02HS) | `IsSmallExtension` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VI 1.4 | `IsSmallExtension` | more general |
| EGA | IV 17.3.7 | `SmoothAt` |  |
| SGA | 1 II 1.1 | `SmoothAt` |  |
| SGA | 3 VIB 1.3 | `SmoothAt` |  |
| SGA | 3 XI 1.2 | `SmoothAt` |  |
| SGA | 3 XI 1.5 | `SmoothAt` |  |
| SGA | 4 XI 2.1 | `SmoothAt` |  |
| SGA | 7 VI 4.5 | `SmoothAt` |  |
| EGA | 0 19.0.2 | `SmoothAt.formallySmooth_stalkMap` | IV |
| EGA | 0 22.6.4 | `SmoothAt.formallySmooth_stalkMap` | special case |
| EGA | IV 17.5.1 | `SmoothAt.formallySmooth_stalkMap` | a ⇒ c |
| EGA | IV 17.5.3 | `SmoothAt.formallySmooth_stalkMap` | partial |
| EGA | IV 6.8.6 | `SmoothAt.formallySmooth_stalkMap` | a ⇒ c′ |
| EGA | 0 22.1.3 | `formallySmooth_stalkMap_smoothAt` | special case |
| SGA | 1 III 2.1 | `formallySmooth_stalkMap_smoothAt` | special case |
| SGA | 1 III 2.2 | `formallySmooth_stalkMap_smoothAt` | (i), special case |
| EGA | 0 22.6.4 | `formallySmooth_stalkMap_smoothAt` | special case |
| EGA | IV 17.5.1 | `formallySmooth_stalkMap_smoothAt` | special case |
| EGA | IV 6.8.6 | `formallySmooth_stalkMap_smoothAt` | c′ ⇒ a |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Smooth/InfinitesimalLifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 116 declarations of the source file 8 are kept. The 108 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 25 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 19 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 37 others belong to declarations left out.
