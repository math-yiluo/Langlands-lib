# Geometric irreducibility of a field algebra

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsGeometricallyIrreducible k S` (an abbreviation) is Mathlib's morphism property `AlgebraicGeometry.GeometricallyIrreducible` of the structure morphism `Spec S ⟶ Spec k`, for a field `k` and a `k`-algebra `S` in one universe. `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct` shows that it holds if and only if `PrimeSpectrum (S ⊗[k] k')` is irreducible for every field extension `k'/k` in that universe; the proof identifies the base change with `Spec (S ⊗[k] k')` by `pullbackSpecIso`. An irreducible space is nonempty, so every such `S ⊗[k] k'` is nonzero.

The module docstring also lists `Algebra.isGeometricallyIrreducible_self` and `Algebra.isGeometricallyIrreducible_polynomial`, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037L](https://stacks.math.columbia.edu/tag/037L) | `Algebra.IsGeometricallyIrreducible` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.2 | `Algebra.IsGeometricallyIrreducible` | special case |
| EGA | IV 4.5.9 | `Algebra.IsGeometricallyIrreducible` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.isGeometricallyIrreducible_polynomial`, `Algebra.isGeometricallyIrreducible_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
