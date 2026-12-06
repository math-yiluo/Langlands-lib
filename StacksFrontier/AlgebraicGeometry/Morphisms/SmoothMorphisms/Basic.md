# Smooth morphisms are syntomic

Module `StacksFrontier.AlgebraicGeometry.Morphisms.SmoothMorphisms.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Smoothness of a scheme morphism implies syntomicity in the library's pointwise affine sense.

`AlgebraicGeometry.syntomic_of_smooth` takes a morphism `f : X ⟶ S` with Mathlib's `Smooth f` and proves `Syntomic f`. At each point it chooses compatible affine neighborhoods and applies the result that a smooth ring map on sections gives a syntomic algebra.

The base-change assertion in the references is Mathlib's `AlgebraicGeometry.smooth_isStableUnderBaseChange`, which preserves smoothness under arbitrary base change.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VD](https://stacks.math.columbia.edu/tag/01VD) | `syntomic_of_smooth` |  |
| [01VB](https://stacks.math.columbia.edu/tag/01VB) | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | the base change of a smooth morphism is smooth |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 1.3 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | more general |
| SGA | 1 II 4.13 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | global ascent |
| SGA | 3 VIB 10.1 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | smooth morphisms |
| SGA | 3 VIB 2.1.2 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | partial |
| SGA | 3 XIX 2.1 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | (i) |
| SGA | 6 VIII 1.6 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | partial |
| SGA | 6 VIII 1.8 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | partial |
| SGA | 6 X 7.13.3 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | partial |
| EGA | IV 17.3.3 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | smooth branch of (iii) |
| EGA | IV 17.7.3 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | (ii) |
| EGA | IV 6.8.2 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | globally smooth f |
| EGA | IV 6.8.3 | `AlgebraicGeometry.smooth_isStableUnderBaseChange` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/SmoothMorphisms/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
