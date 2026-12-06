# Curves over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.StacksIsCurve` is the class on a structure morphism f : X → Spec k requiring a variety over k whose underlying space has Krull dimension one. The variety condition includes integrality of X, separatedness, and finite type of f. `isCurve_iff` expresses the class as the conjunction of the variety and dimension conditions, by projections and construction of the class.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A23](https://stacks.math.columbia.edu/tag/0A23) | `StacksIsCurve` |  |
| [03RE](https://stacks.math.columbia.edu/tag/03RE) | `StacksIsCurve` | the curve clause |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.4.2 | `StacksIsCurve` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Curve/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsCurve` is `AlgebraicGeometry.StacksIsCurve` here; `AlgebraicGeometry.IsCurve.mk` is `AlgebraicGeometry.StacksIsCurve.mk` here; `AlgebraicGeometry.IsCurve.toIsVariety` is `AlgebraicGeometry.StacksIsCurve.toStacksIsVariety` here; `AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one` is `AlgebraicGeometry.StacksIsCurve.topologicalKrullDim_eq_one` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
