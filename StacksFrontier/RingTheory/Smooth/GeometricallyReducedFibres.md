# Smooth morphisms have geometrically reduced fibres

Module `StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a smooth morphism f : X ⟶ Y, every pullback along a field-valued point Spec K ⟶ Y is a reduced scheme.

`AlgebraicGeometry.isReduced_of_smooth_of_isAffine` proves that X is reduced if Y is affine and reduced and f is smooth. `AlgebraicGeometry.geometricallyReduced_of_smooth` gives Mathlib’s `GeometricallyReduced f` for a smooth morphism over an arbitrary base scheme.

Over a reduced affine target, sections on affine opens of X are smooth algebras over a reduced ring and hence reduced. Smoothness survives base change to Spec K, where the affine result applies.

The theorem gives the geometric-reducedness part of Tag 056T. Stacks 056T, stated over a field, also gives geometric regularity and normality, which the file does not prove. The affine algebra argument uses Tag 033B.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056T](https://stacks.math.columbia.edu/tag/056T) | `geometricallyReduced_of_smooth` | geometrically reduced |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.2 | `geometricallyReduced_of_smooth` | smooth ⇒ reduced |
| SGA | 1 II 3.1 | `geometricallyReduced_of_smooth` | base a field, reduced |
| EGA | IV 7.3.9 | `geometricallyReduced_of_smooth` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/GeometricallyReducedFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
