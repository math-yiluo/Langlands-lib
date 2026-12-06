# Composition of quasi-projective morphisms

Module `StacksFrontier.AlgebraicGeometry.QuasiProjective.Composite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-projective morphisms `f : X ⟶ Y` and `g : Y ⟶ S` with `S` quasi-compact, `StacksIsQuasiProjective.comp` proves quasi-projectivity of `f ≫ g` (Stacks Project, Tag 0C4M). The locally finite type conditions compose. If `L` is ample relative to `f` and `M` is ample relative to `g`, the proof takes `L ⊗ f^*M^⊗n` as the relatively ample invertible module for the composite, where `n` is the threshold provided by `Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp` (Tag 0C4K). Quasi-compactness of `S` enters at this threshold argument; no quasi-separatedness assumption is imposed on `S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C4M](https://stacks.math.columbia.edu/tag/0C4M) | `comp` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.6.4 | `comp` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjective/Composite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsQuasiProjective.comp` is `AlgebraicGeometry.StacksIsQuasiProjective.comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
