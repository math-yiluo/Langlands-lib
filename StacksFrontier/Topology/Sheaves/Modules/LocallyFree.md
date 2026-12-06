# Finite locally free sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Modules.LocallyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules M over a sheaf of rings R on a site, `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M` asks for Mathlib's local generator data of M (a cover and, over each member, a family of sections) that is locally free data, the generating map from the free module being an isomorphism, with finite index types. `IsFiniteLocallyFreeOfRank M r` asks instead that every index type be equivalent to `Fin r`. An instance deduces Mathlib's `IsLocallyFree` from finite local freeness, and `IsFiniteLocallyFreeOfRank.isFiniteLocallyFree` forgets the rank; it is a theorem, not an instance, since r cannot be inferred. `IsFiniteLocallyFreeOfRank.of_iso` transports the rank-r property along an isomorphism M ≅ N, keeping the cover and the index types.

Both classes assume `HasWeakSheafify` and `WEqualsLocallyBijective` for abelian presheaves on every slice of the site. The module docstring also lists the restriction of a finite basis from one slice to a smaller one, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01C6](https://stacks.math.columbia.edu/tag/01C6) | `IsFiniteLocallyFree` | (2) |
| [01C6](https://stacks.math.columbia.edu/tag/01C6) | `IsFiniteLocallyFreeOfRank` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.1 | `IsFiniteLocallyFree` | finite rank |
| EGA | 0 5.4.1 | `IsFiniteLocallyFreeOfRank` | rank n |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/LocallyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.overCofanIsColimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
