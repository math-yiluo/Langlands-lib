# Normality of a scheme morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.NormalMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism f is normal at a source point x (`Scheme.Hom.IsNormalAt`, written `f.IsNormalAt x`) if it is flat at x and its fibre over the residue field of f(x) is geometrically normal at the point `f.asFiber x`. It is normal (`Scheme.Hom.IsNormal`) if this holds at every source point. These are definitions only; the file asserts no openness or base-change theorem. They are properties of a morphism, not to be confused with `AlgebraicGeometry.IsNormal` for schemes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0390](https://stacks.math.columbia.edu/tag/0390) | `IsNormalAt` | part (1) |
| [0390](https://stacks.math.columbia.edu/tag/0390) | `IsNormal` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.8.1 | `IsNormalAt` |  |
| EGA | IV 6.8.1 | `IsNormal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/NormalMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
