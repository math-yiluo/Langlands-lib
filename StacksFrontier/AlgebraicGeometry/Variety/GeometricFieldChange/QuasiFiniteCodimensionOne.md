# Quasi-finiteness over a point of local dimension at most one

Module `StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every generic point of an irreducible component lies in every dense open subset, in a Noetherian space and in a locally Noetherian scheme.

- `AlgebraicGeometry.genericPoints_mem_dense_open` proves this in a Noetherian topological space. The component of which y is the generic point has a nonempty open subset, which meets the dense open, and y specializes to every point of that subset.
- `scheme_genericPoints_mem_dense_open` gives the same for a locally Noetherian scheme, which need not be a Noetherian space, by applying the first lemma on an affine open containing the point, where it is still a generic point.

For a locally finite type morphism `f : X ⟶ Y` and a point y whose local ring is Noetherian of dimension at most one, `quasiFiniteAt_of_target_stalk_dimension_le_one` gives quasi-finiteness at every point above y under any of four hypotheses: algebraic residue extensions at all generic points of X; algebraic residue extensions at those generic points whose images specialize to y; quasi-finiteness at all generic points; or density of the quasi-finite locus when Y is locally Noetherian.

The dimension comparison gives local dimension zero at each point of the fibre from the generic-point hypotheses. For proper f, the same criterion makes the fibre discrete. Compactness then makes it finite, and `exists_isFinite_morphismRestrict_of_ringKrullDim_stalk_le_one` takes a neighbourhood of y on which f is finite.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AB6](https://stacks.math.columbia.edu/tag/0AB6) | `quasiFiniteAt_of_target_stalk_dimension_le_one` |  |
| [0AB7](https://stacks.math.columbia.edu/tag/0AB7) | `exists_isFinite_morphismRestrict_of_ringKrullDim_stalk_le_one` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.4 | `genericPoints_mem_dense_open` | special case |
| SGA | 6 X 7.16 | `fiber_isLocallyNoetherian` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/GeometricFieldChange/QuasiFiniteCodimensionOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
