# Geometric irreducibility and irreducible component counts of fibres

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.IrreducibleComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`geometricFiber f y K` is the base change of the ordinary fibre at y from its residue field to a field extension K. `geometricIrreducibleComponentCount` gives the extended cardinality of irreducible components after extending to a separable closure. The independence theorem `encard_irreducibleComponents_geometricFiber` shows that any separably closed extension computes the same count, by embedding the separable closure and using invariance of the component count under further extension.

For the canonical pullback of f along g, `geometricIrreducibleComponentCount_pullback` identifies the count function with that for f composed with g. This uses the comparison over a common separably closed extension of the two residue fields. `geometricallyIrreducibleFiberLocus_baseChange` gives the inverse-image identity for the geometric irreducibility locus by comparing the fibres along the residue-field extension. These are Tags 0556 and 0555 respectively.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0556](https://stacks.math.columbia.edu/tag/0556) | `geometricIrreducibleComponentCount` | the function |
| [0556](https://stacks.math.columbia.edu/tag/0556) | `encard_irreducibleComponents_geometricFiber` | well-definedness |
| [0556](https://stacks.math.columbia.edu/tag/0556) | `geometricIrreducibleComponentCount_pullback` | base change |
| [0555](https://stacks.math.columbia.edu/tag/0555) | `geometricallyIrreducibleFiberLocus_baseChange` | the locus pulls back under the chosen fibre product |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.2 | `geometricIrreducibleComponentCount` | more general |
| EGA | IV 4.7.4 | `geometricIrreducibleComponentCount` | more general |
| EGA | IV 4.5.1 | `encard_irreducibleComponents_geometricFiber` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/IrreducibleComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
