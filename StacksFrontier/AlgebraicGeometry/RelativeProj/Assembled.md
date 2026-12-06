# Relative Proj from a quasi-coherent graded algebra

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Assembled`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a quasi-coherent nonnegatively graded algebra on a scheme S, given as a `SheafGradedAlgebra S`, and let U ⊆ V be affine opens of S. Restriction of sections from V to U induces a morphism of projective spectra Proj Γ(U, A) → Proj Γ(V, A), and `projInclusionDomain_eq_top` (Tag 01NO) shows it is defined everywhere; `projInclusionMap` is that morphism. `projInclusion_isPullback` (Tag 01NO) shows that it forms a cartesian square with the structure morphisms `projInclusionToOpen` to U and V and the inclusion U ⊆ V. Both are the corresponding results of `RelativeProjGeneral` applied to the graded algebra of sections of A.

`RelativeProjData` is a scheme over S with a chart Proj Γ(U, A) → X over each affine open U, each chart square over U ⊆ S cartesian, and the charts compatible with `projInclusionMap`. `relativeProj` (Tag 01NQ) constructs one: the scheme is the colimit of the charts over the affine Zariski site of S. Nothing is said about uniqueness of this datum or about properties of its structure morphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NO](https://stacks.math.columbia.edu/tag/01NO) | `projInclusionDomain_eq_top` | the everywhere-defined morphism |
| [01NO](https://stacks.math.columbia.edu/tag/01NO) | `projInclusion_isPullback` | the cartesian square |
| [01NQ](https://stacks.math.columbia.edu/tag/01NQ) | `relativeProj` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.2 | `relativeProj` | existence |
| EGA | II 8.3.1 | `relativeProj` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Assembled.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
