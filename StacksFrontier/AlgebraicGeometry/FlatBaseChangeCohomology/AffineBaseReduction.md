# Affine-base reduction for the ordinary base-change map

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineBaseReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square of schemes `g' ≫ f = f' ≫ g`, the canonical comparison is `g^* f_* M ⟶ f'_* g'^* M` (`AffinePushforward.baseChangeNatTrans`). `baseChangeNatTrans_pasteBase_app` expresses the comparison for pasted base squares as the composite of comparisons with the pullback composition isomorphisms. `restrictBasesSquare` shows that restricting the bases to opens U of S and V ⊆ g⁻¹(U) of S', and the sources to their preimages, gives again a commutative square; `isPullback_restrictBasesSquare` shows a cartesian square stays cartesian under this operation.

`isIso_baseChangeNatTrans_restrictBases` uses the invertible comparison for restriction along open immersions and pasting to carry invertibility from the doubly restricted square to restriction of the original comparison. `isIso_baseChangeNatTrans_of_isOpenCover_le` then tests invertibility on a cover of the new base. `isIso_baseChangeNatTrans_of_affineBases` specializes to all pairs of affine opens U and V ⊆ g⁻¹(U), which cover the new base by the affine basis. Flatness and quasi-coherence are not needed for this reduction, but invertibility on the charts is a hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/AffineBaseReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
