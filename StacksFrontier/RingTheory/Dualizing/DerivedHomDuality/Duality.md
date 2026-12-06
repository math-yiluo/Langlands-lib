# Derived duality on objects with finite cohomology

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.Duality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `D = RHom_A(−, ω)` derived Hom into an object `ω` (standard model of `D(A)`).

- `Dualizing.bidualityMor_naturality`: for any derived tensor–Hom adjunction, the biduality morphism `K → RHom(RHom(K, ω), ω)`, the transpose of evaluation after tensor symmetry, is natural in `K`.
- `Dualizing.derivedBiduality`: these morphisms as a natural transformation `𝟭 ⟶ opOp ⋙ D.op ⋙ D` on `D(A)`.
- `Dualizing.CoherentDerivedCategory`: the full subcategory of objects whose cohomology modules are all finite.

For `A` Noetherian and `ω` a dualizing complex, `Dualizing.coherentDualizingDerivedHomFunctor` restricts `D` to that subcategory, and `Dualizing.coherentDerivedBiduality` restricts biduality.

- `Dualizing.dualizingDerivedHom_biduality_isIso`, `Dualizing.coherentDerivedBidualityIso`: there biduality is a natural isomorphism, componentwise by `isIso_dualizingBidualityMor_of_finiteCohomology`.
- `Dualizing.coherentDualizingDerivedHom_isEquivalence`: the restricted `D` is an anti-equivalence.

The last follows from `Dualizing.isEquivalence_of_opOpNatIso`: a functor `F : Cᵒᵖ ⥤ C` with a natural isomorphism `𝟭 C ≅ opOp C ⋙ F.op ⋙ F` is faithful, full and essentially surjective (`faithful_of_opOpNatIso`, `full_of_opOpNatIso`, `essSurj_of_opOpNatIso`).

The module docstring also announces a bounded anti-equivalence and the exchange of boundedness, which the file does not hold.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7C](https://stacks.math.columbia.edu/tag/0A7C) | `derivedBiduality` | canonical biduality morphism |
| [0A7C](https://stacks.math.columbia.edu/tag/0A7C) | `dualizingDerivedHom_biduality_isIso` | canonical biduality |
| [0A7C](https://stacks.math.columbia.edu/tag/0A7C) | `coherentDualizingDerivedHom_isEquivalence` | the anti-equivalence on coherent objects |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 I App.7.3 | `coherentDualizingDerivedHom_isEquivalence` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/Duality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 13 are kept. The 8 left out are not needed by the results for which the extract is made: `Dualizing.BoundedCoherentDerivedCategory`, `Dualizing.boundedCoherentDerivedBiduality`, `Dualizing.boundedCoherentDerivedBidualityIso`, `Dualizing.boundedCoherentDerivedBiduality_isIso`, `Dualizing.boundedCoherentDualizingDerivedHomFunctor`, `Dualizing.boundedCoherentDualizingDerivedHom_isEquivalence`, `Dualizing.dualizingDerivedHom_minus_iff_plus`, `Dualizing.dualizingDerivedHom_plus_iff_minus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
