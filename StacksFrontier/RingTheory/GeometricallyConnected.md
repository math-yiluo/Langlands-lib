# Geometric connectedness over a separably closed field

Module `StacksFrontier.RingTheory.GeometricallyConnected`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum`: let `k` be a separably closed field and `R` a `k`-algebra. Then `R` is geometrically connected over `k` (`Algebra.IsGeometricallyConnected`) if and only if `Spec R` is connected. It is a restatement of `Stacks.RingTheory.SepClosedConnected.solution`, which uses the criterion that geometric connectedness may be tested on finite separable extensions `K/k`: each such `K` is `k` itself, so `K ⊗[k] R ≅ R`. A connected space is nonempty, so the zero ring is not geometrically connected.

The module docstring also announces `IsConnectedSpec` and results on subalgebras, finitely generated subalgebras and directed colimits (Tag 037V); none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037U](https://stacks.math.columbia.edu/tag/037U) | `Algebra.isGeometricallyConnected_iff_connectedSpace_primeSpectrum` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyConnected.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 3 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
