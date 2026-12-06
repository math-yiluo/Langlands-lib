# Geometrically integral fibres in étale neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_etaleNeighborhood_geometricallyIntegral` treats a normal finitely presented morphism Y → S and a geometrically irreducible open of the fibre at s. After an affine elementary étale neighbourhood of s, there is a quasi-compact open of the base-changed source with geometrically integral fibres whose trace over the distinguished point is the pulled-back fibre open.

For a locally finite-type f : X → S and x ∈ X, `exists_finite_over_smooth` gives elementary étale neighbourhoods of x and f(x) in which the map factors as a finite map followed by a smooth map with geometrically integral fibres. The relative dimension is the local fibre dimension at x; the finite map has only the marked point over its image there, and the smooth map induces a purely transcendental extension of the marked residue fields. If f is locally finitely presented, the finite map is finitely presented. Both results apply the conditional étale-neighbourhood constructions to the established geometric-irreducibility shrinking and generalization stability. The module docstring also lists nine further results (Tags 055A to 055W and 057I) that are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [057J](https://stacks.math.columbia.edu/tag/057J) | `exists_etaleNeighborhood_geometricallyIntegral` |  |
| [057K](https://stacks.math.columbia.edu/tag/057K) | `exists_finite_over_smooth` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ShrinkingConsequences.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ConnectedAlongSection.clopenLocusAfterShrinking`, `AlgebraicGeometry.ConnectedAlongSection.isLocallyConstructible_locus`, `AlgebraicGeometry.ConnectedAlongSection.isOpen_locus`, `AlgebraicGeometry.ConnectedAlongSection.locus_mem_nhdsSet_fiberComponent`, `AlgebraicGeometry.exists_compactOpen_geometricallyConnected_fibers`, `AlgebraicGeometry.exists_etaleNeighborhood_geometricallyConnected`, `AlgebraicGeometry.exists_open_geometricIrreducibleComponentCount_constant`, `AlgebraicGeometry.geometricallyConnectedAfterShrinking`, `AlgebraicGeometry.isLocallyConstructible_level_geometricIrreducibleComponentCount`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
