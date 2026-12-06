# Finite normalization from a regular alteration

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ImpliedProperties.FiniteNormalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`normalization_isFinite_of_regular_alteration` proves the finiteness clause of Tag 0BGG: the normalization of an integral locally Noetherian scheme admitting a regular alteration is finite. Quasi-compactness of the original scheme is not assumed; the proof checks finiteness on affine opens.

Over an affine open of the target, proper finiteness of global sections makes the ring of sections on the inverse image a finite algebra over the target ring. Dominance gives an injection, and regularity makes this extension integrally closed. The integral closure of the target ring in its fraction field embeds into that finite extension, so Noetherianness makes it finite as a module. The affine description of normalization then gives finite morphisms on the restrictions. The dense regular open, the other clause of Tag 0BGG, is not asserted here.

A comment at the end of the file describes a separate proof for an alteration that is itself finite; that proof is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGG](https://stacks.math.columbia.edu/tag/0BGG) | `normalization_isFinite_of_regular_alteration` | finiteness of the normalization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ImpliedProperties/FiniteNormalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.normalization_isFinite_of_isFinite_regular_alteration`, `AlgebraicGeometry.normalization_restrict_isFinite_of_isFinite_regular_alteration`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
