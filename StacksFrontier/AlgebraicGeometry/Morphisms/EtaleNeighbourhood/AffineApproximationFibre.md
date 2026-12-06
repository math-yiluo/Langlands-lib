# Constructibility of the geometrically irreducible fibre locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isLocallyConstructible_geometricallyIrreducible_fiber` says that for a morphism f : X ⟶ Y of finite presentation, the points y ∈ Y whose scheme-theoretic fibre is geometrically irreducible over κ(y) form a locally constructible subset of Y.

After extending the residue field to its separable closure, geometric irreducibility is equivalent to having exactly one irreducible component. The proof identifies the locus with the level set at one of the geometric component count, and applies local constructibility of that level set using the shrinking results for irreducible components and geometric irreducibility of fibres (`irreducibleComponentsLowerBoundAfterShrinking`, `geometricallyIrreducibleAfterShrinking`).

The module docstring announces Noetherian approximation results for affine morphisms with geometrically irreducible, connected or reduced fibres; the file holds none of them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.2 | `geometricallyIrreducible_fiber_iff_componentCount_eq_one` | more general |
| EGA | IV 9.7.7 | `isLocallyConstructible_geometricallyIrreducible_fiber` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/AffineApproximationFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyConnected`, `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyIrreducible`, `AlgebraicGeometry.exists_finiteTypeAffineModel_geometricallyReduced`, `AlgebraicGeometry.geometricallyConnectedFiberLocus_eq_preimage_of_isPullback`, `AlgebraicGeometry.isLocallyConstructible_geometricallyConnected_fiber`, `AlgebraicGeometry.nonempty_finiteTypeAffineModel_of_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
