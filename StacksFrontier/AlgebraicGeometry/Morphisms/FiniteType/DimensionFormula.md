# Dimension bounds for locally finite-type morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant locally finite-type morphism f : X ⟶ S of integral schemes with S locally Noetherian, `localDimension_add_trdeg_le` bounds `dim 𝒪_{X,x} + trdeg_{κ(f x)} κ(x)` by `dim 𝒪_{S,f x} + trdeg_{K(S)} K(X)`. The theorem `localDimension_add_trdeg_eq` gives equality if S is universally catenary. Both use affine neighborhoods and the ring dimension formula, identifying the local heights, residue fields, and function fields with those of the affine model.

For arbitrary X and S under the same finite-type and Noetherian hypotheses, `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` replaces the function-field term by the supremum of the residue-field transcendence degrees at generic points of components containing x (`genericResidueFieldTranscendenceDegreeAt f x`, built from `residueFieldTranscendenceDegree`, which takes values in ℕ∞ through `Cardinal.toENat`); no integrality or dominance is assumed. For each minimal prime of the source stalk, apply the integral inequality to the reduced closure of the corresponding generic point and the reduced closure of its image, then take the supremum over those primes. Taking the supremum over x gives `topologicalKrullDim_le_add_iSup_residueFieldTrdeg`, which bounds `dim X` by `dim S` plus the supremum over all component generic points of X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JU](https://stacks.math.columbia.edu/tag/02JU) | `localDimension_add_trdeg_le` | dimension-formula inequality |
| [02JU](https://stacks.math.columbia.edu/tag/02JU) | `localDimension_add_trdeg_eq` | universally catenary equality |
| [0BAE](https://stacks.math.columbia.edu/tag/0BAE) | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` |  |
| [0BAG](https://stacks.math.columbia.edu/tag/0BAG) | `topologicalKrullDim_le_add_iSup_residueFieldTrdeg` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.5.7 | `trdeg_appLE_eq_functionField` | more general |
| EGA | IV 13.2.4 | `exists_map_reducedPointClosure` | partial |
| EGA | 0 16.1.1 | `ringKrullDim_eq_iSup_minimalPrimes_quotient` |  |
| EGA | IV 14.2.4 | `ringKrullDim_eq_iSup_minimalPrimes_quotient` | special case |
| EGA | I 7.2.8 | `fromSpecStalk_genericPoint` | partial |
| EGA | IV 13.3.4 | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` | partial |
| EGA | IV 5.5.6 | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` | partial |
| EGA | IV 5.5.7 | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` | more general |
| EGA | IV 5.5.8 | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` | more general |
| EGA | IV 5.6.5 | `ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le` | more general |
| EGA | IV 5.6.6 | `topologicalKrullDim_le_add_iSup_residueFieldTrdeg` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 11 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
