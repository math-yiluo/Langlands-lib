# Realizing finite separable extensions in affine étale neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.ResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `s ∈ S` and a finite separable extension `K/κ(s)`, there exists an affine pointed étale neighbourhood `(U, u) → (S, s)` with a `κ(s)`-algebra isomorphism `κ(u) ≅ K` (`AlgebraicGeometry.exists_etaleNeighborhood_residueField_algEquiv_and_isAffine`). `exists_etaleNeighborhood_residueField_algEquiv` drops the affineness from the conclusion.

Choose an affine chart at s, realize the extension using an étale algebra over its ring with a prime over the chosen base prime, and compose with the chart immersion. `chartResidueFieldMap_bridge` compares the maps on residue fields for this composite, ensuring the isomorphism respects the prescribed `κ(s)`-algebra structures.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02LF](https://stacks.math.columbia.edu/tag/02LF) | `exists_etaleNeighborhood_residueField_algEquiv` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.8.6 | `exists_etaleNeighborhood_residueField_algEquiv_and_isAffine` | more general |
| SGA | 2 XIV 3.4 | `exists_etaleNeighborhood_residueField_algEquiv_and_isAffine` |  |
| SGA | 2 XIV 3.4 | `exists_etaleNeighborhood_residueField_algEquiv` |  |
| EGA | IV 18.8.6 | `exists_etaleNeighborhood_residueField_algEquiv` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/ResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
