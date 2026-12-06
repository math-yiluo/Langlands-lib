# Vanishing of higher direct images along an affine morphism

Module `StacksFrontier.AlgebraicGeometry.AffineHigherDirectImage.Vanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism `f : X ⟶ S` and module `F` on `X`, `isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage` gives `Rⁿf_* F = 0` if `Hⁿ(f⁻¹(V),F)` vanishes on a basis of opens `V` of `S`. The degree is a natural number evaluated in the integer-indexed functor, and the statement itself does not require positivity, affineness, or quasi-coherence.

The higher direct image is the sheafification, as a sheaf of modules, of the presheaf `V ↦ Hⁿ(f⁻¹(V),F)`; read as a presheaf of abelian groups this is `preimageCohomologyPresheaf`, and forgetting the module structure turns the one sheafification into the other. `isZero_sheafification_of_isZero_on_basis` shows that a presheaf of abelian groups vanishing on a basis has zero sheafification: stalks vanish and sheafification preserves them. `isZero_presheaf_of_isZero_stalks` shows that a sheaf of abelian groups with zero stalks has zero underlying presheaf. The functor from module sheaves to abelian sheaves reflects isomorphisms, so this gives vanishing in the module category.

## The affine case

For `f` affine and `F` quasi-coherent, the inverse image of every affine open is affine, and positive cohomology vanishes there. This proves `isZero_rightDerivedPlus_pushforward_nat` in a positive natural degree, hence `isZero_rightDerivedPlus_pushforward` (Tag 01XC) in every positive integer degree, with `isZero_rightDerived_pushforward` the version for Mathlib's natural-number-indexed `rightDerived`. Since pushforward is left exact, the vanishing also yields `rightAcyclic_pushforward`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XC](https://stacks.math.columbia.edu/tag/01XC) | `isZero_rightDerivedPlus_pushforward` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineHigherDirectImage/Vanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineHigherDirectImage.isZero_preimageCohomologyPresheaf_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
