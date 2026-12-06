# Fibres of morphisms locally of finite type

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finite type morphism `f : X → Y`, the fibre `X_y` is locally of finite type over `κ(y)` (`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField`), by base change to the spectrum of that field. For compatible structure maps of `X, Y` to a field k, local finite type of `X/k` already implies local finite type of f, yielding `AlgebraicGeometry.locallyOfFiniteType_fiberToSpecResidueField` without assuming local finite type of `Y/k`.

A fibre is thus locally Noetherian (`isLocallyNoetherian_fiber_of_locallyOfFiniteType`). If f is also quasi-compact, the fibre is quasi-compact and hence Noetherian, so has finitely many irreducible components (`finite_irreducibleComponents_fiber`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B2L](https://stacks.math.columbia.edu/tag/0B2L) | `locallyOfFiniteType_fiberToSpecResidueField` | locally_algebraic_fibre |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.4.11 | `Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Fibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
