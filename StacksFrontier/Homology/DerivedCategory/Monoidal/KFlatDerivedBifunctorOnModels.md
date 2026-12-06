# Comparing derived tensors on K-flat models

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatDerivedBifunctorOnModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be an abelian monoidal category whose tensor product is additive in each variable and preserves initial objects in each variable, with the graded-object tensor hypotheses of the monoidal structure on `CochainComplex A ℤ`, a braiding on `CochainComplex A ℤ`, a derived category, and `hres`: every complex receives a quasi-isomorphism from a K-flat complex. The file computes the comparison between the tensor product of the monoidal derived category `derivedMonoidal` and the derived bifunctor `derivedBifunctor (curriedTensor A)` on K-flat complexes.

## Main results

- `derivedMonoidalTensorIso_hom`: the comparison `derivedMonoidalTensorIso` has the same `hom` as `derivedLocalizedTensorIso` (its `eqToIso` factor is the identity).
- `derivedTensorCompare X Y : X ⊗ Y ⟶ derivedBifunctor X Y` is the component of `derivedLocalizedTensorIso`; `derivedTensorCompare_naturality_left` and `derivedTensorCompare_naturality_right` give its naturality.
- `derivedTensorCompare_kFlat` (from `derivedLocalizedTensorIso_hom_app_app`): for K-flat `K`, `L`, at the classes of `K` and `L` it is Mathlib's localized tensorator `derivedMu` followed by the inverse of the descent datum `derivedBifunctorMu` of `derivedBifunctor`.
- `derivedTensorCompare_comp_comparison`: for K-flat `K`, `L`, `derivedTensorCompare (Q K) (Q L)` followed by `comparison (curriedTensor A) K L` equals `derivedTensorIso`, the K-flat comparison of `derivedMonoidal`.

The computation at K-flat objects is `Localization.lift₂NatTrans_app_app` for the identity transformation. The last theorem writes both comparisons as composites of five factors (`derivedTensorIso_hom_eq`, `derivedTensorCompare_comp_comparison_eq`, both by `rfl`), cancels an epimorphism, moves the bridges by naturality and cancels the descent datum, which the two carry in opposite directions.

## Watch for

The module docstring names the last result `derivedMonoidalTensorIso_hom_app_app_comp_comparison`; in the file it is `derivedTensorCompare_comp_comparison`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatDerivedBifunctorOnModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatMonoidal.lifting₂Iso_totalToHomotopy_app_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
