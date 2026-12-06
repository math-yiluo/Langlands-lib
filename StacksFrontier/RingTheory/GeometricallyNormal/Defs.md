# Geometric normality over a field

Module `StacksFrontier.RingTheory.GeometricallyNormal.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsGeometricallyNormal k A` asks that the scalar extension of a `k`-algebra `A` to every field extension of `k` in the base field's universe be a normal ring. Its single field is `Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct`, giving `IsNormalRing (k' ⊗[k] A)` for each `k'`, and its constructor is `Algebra.IsGeometricallyNormal.mk`. Normality is the library's `IsNormalRing`: every localization at a prime is an integrally closed domain. The class does not assume a finite type algebra.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0380](https://stacks.math.columbia.edu/tag/0380) | `IsGeometricallyNormal` | The first of the four equivalent conditions of Lemma 037Z, a normal ring being spelled by the library's `IsNormalRing` (Definition 00GV); the other three are criteria for it, through `Algebra.isNormalRing_tensorProduct_tfae`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.7.6 | `IsGeometricallyNormal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyNormal/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
