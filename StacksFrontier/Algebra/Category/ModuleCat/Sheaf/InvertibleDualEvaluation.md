# The dual of an invertible sheaf of modules on a ringed site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleDualEvaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be an invertible sheaf of modules over a ringed site, with invertibility meaning that tensoring by L is an equivalence. Put Lᵛ = SheafHom(L,𝒪). In `Stacks.SheafOfModules`, the definition `exactPairingDualSheafOfIsInvertible` exhibits Lᵛ as a left dual with the canonical evaluation and coevaluation. All pairs (V, n) for which L|_V is a retract of a free sheaf of rank n form the index type `InvertibleSummandIndex`, with projections `invertibleSummandObj`, `invertibleSummandRank` and chosen retractions `invertibleSummandRetract`; for invertible L these objects cover the final object of the site by `coversTop_invertibleSummandObj`. The proof uses the local finite-free splitting of invertible modules, and `piUnitIsoFree` identifies finite products of copies of 𝒪 with finite free sheaves via the biproduct, so that a split mono into such a product gives a retract onto a finite free sheaf (`retractFreeOfIsSplitMono`).

The theorem `Invertible.isIso_evaluation` proves that Lᵛ ⊗ L ⟶ 𝒪 is an isomorphism. The local retracts supply the duality identities, and right tensoring with L is an equivalence, so the evaluation of the exact pairing is invertible. Given any N and an isomorphism L ⊗ N ≅ 𝒪, `Invertible.tensorInverseIsoDualSheaf` gives N ≅ Lᵛ. The given isomorphism and evaluation both yield two-sided inverses by braiding, so uniqueness of tensor inverses gives the comparison.

The dual is the internal Hom sheaf and the tensor is in the strict monoidal structure on module sheaves. Rings and modules take values in the maximum of the two site universes, except in `piUnitIsoFree` and `retractFreeOfIsSplitMono`, which hold over any sheaf of rings on any site. The results use weak sheafification of abelian presheaves and its local-bijectivity characterization on the site and its slices; there is no condition on stalks. The module docstring also announces that Lᵛ is invertible and the evaluation in the other tensor order; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CT](https://stacks.math.columbia.edu/tag/01CT) | `isIso_evaluation` | evaluation |
| [040A](https://stacks.math.columbia.edu/tag/040A) | `isIso_evaluation` | part (2) |
| [0B8N](https://stacks.math.columbia.edu/tag/0B8N) | `tensorInverseIsoDualSheaf` | (c) |
| [0B8K](https://stacks.math.columbia.edu/tag/0B8K) | `tensorInverseIsoDualSheaf` | the tensor inverse is the dual |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.3 | `isIso_evaluation` | more general |
| SGA | 6 VIII 3.5 | `tensorInverseIsoDualSheaf` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleDualEvaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf`, `Stacks.SheafOfModules.Invertible.isIso_tensorSheafBraiding_hom_comp_evaluation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
