# Krull dimension and generic points of schemes

Module `StacksFrontier.AlgebraicGeometry.Properties.Dimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme X, `AlgebraicGeometry.topologicalKrullDim_eq_iSup_krullDimOfRing_stalk` gives dim X = supₓ dim 𝒪ₓ in `WithBot ℕ∞`, by writing the dimension as a supremum of coheights of irreducible closed subsets, which at the corresponding points are the dimensions of the stalks.

For locally Noetherian X, `AlgebraicGeometry.topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint` identifies zero local topological dimension (`stacksTopologicalKrullDimAt`, not the dimension of the stalk) with {x} being open. A dimension-zero neighbourhood is locally Artinian, hence discrete; conversely, an open singleton has dimension zero.

`AlgebraicGeometry.mem_genericPoints_iff_isMax`, with no Noetherian hypothesis, says that x is the generic point of an irreducible component exactly when it has no proper generalization; the proof compares the closure of x with a component containing it and that component's generic point.

The module docstring also announces Artinian local rings and a decomposition into spectra of local rings in dimension at most zero, and a characterization of generic points by stalk dimension; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04MU](https://stacks.math.columbia.edu/tag/04MU) | `topologicalKrullDim_eq_iSup_krullDimOfRing_stalk` | dimension_sup_local_rings |
| [0H7C](https://stacks.math.columbia.edu/tag/0H7C) | `topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint` |  |
| [04MT](https://stacks.math.columbia.edu/tag/04MT) | `topologicalKrullDim` | dimension of a scheme |
| [04MT](https://stacks.math.columbia.edu/tag/04MT) | `stacksTopologicalKrullDimAt` | dimension of a scheme at a point |
| [04MU](https://stacks.math.columbia.edu/tag/04MU) | `TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim` | dimension_sup_at_points |
| [04MU](https://stacks.math.columbia.edu/tag/04MU) | `TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim` | dimension_sup_at_points |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.1.4 | `topologicalKrullDim_eq_iSup_krullDimOfRing_stalk` |  |
| EGA | 0 14.1.10 | `topologicalKrullDimAt_eq_zero_of_isOpen_singleton` | more general |
| EGA | 0 14.1.10 | `topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint` | loc. Noetherian scheme |
| EGA | 0 14.1.2 | `topologicalKrullDim` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Dimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isArtinianRing_stalk_of_topologicalKrullDim_le_zero`, `AlgebraicGeometry.isIso_sigmaFromSpecStalk_of_topologicalKrullDim_le_zero`, `AlgebraicGeometry.ringKrullDim_stalk_eq_zero_iff_mem_genericPoints`, `AlgebraicGeometry.sigmaFromSpecStalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
