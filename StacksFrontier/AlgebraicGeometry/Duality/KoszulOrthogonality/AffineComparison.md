# Koszul detection after affine derived comparison

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.AffineComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X = Spec A, f₁, …, f_r ∈ A, U = D(f₁) ∪ … ∪ D(f_r) (`openComplement f`), and K = `koszulObject f` the sheafified Koszul object of the sequence. The derived categories are the locally small models, made local instances by the file. For M in D(𝒪_X) with quasi-coherent cohomology sheaves (`DerivedCategoryB.derivedCategoryB`) whose derived restriction to U is zero, `Stacks.Koszul.Truncation.isZero_homology_of_forall_hom_koszulObject_eq_zero` gives `H^q(M) = 0` if all maps K⟦−q⟧ ⟶ M vanish. `Stacks.Koszul.Truncation.isZero_of_forall_hom_koszulObject_eq_zero` gives M = 0 under the vanishing for every shift.

The affine derived comparison presents M as the derived sheafification of N = RΓ(X, M) in D(A), the counit being invertible (`AlgebraicGeometry.isIso_derivedTildeQuasicoherentAdjunction_counit_app`). By `Stacks.Duality.OpenImmersion.isZero_restrictFunctor_homology_of_isZero_derivedRestrict`, `Stacks.Koszul.Truncation.nonempty_homology_derivedTilde_iso` and `Stacks.Koszul.Truncation.torsion_of_isZero_restrict_tilde`, every cohomology element of N is killed by a power of each f_i: its localization at f_i is zero. Full faithfulness transports the map-vanishing hypothesis to the Koszul object in D(A) (`AlgebraicGeometry.hom_eq_zero_of_hom_mapHomologicalComplex_eq_zero`), the ring-level criterion applies there, and exact sheafification transports the homology conclusion back.

The file also proves that derived open restriction preserves quasi-coherent cohomology (`Stacks.Duality.OpenImmersion.derivedCategoryB_derivedRestrict`) and that objects with quasi-coherent cohomology are closed under cones (`AlgebraicGeometry.derivedCategoryB_obj₃_of_distTriang`). With `DerivedCategoryB.derivedCategoryB_q_obj_iff`, `DerivedCategoryB.derivedCategoryB_of_iso`, `Stacks.DerivedModel.exists_isKInjective_iso` and `Stacks.DerivedModel.derivedPushforwardQIsoOfIsKInjective` (Rg_* of a K-injective complex at any models), `Stacks.DerivedModel.derivedCategoryB_derivedPushforward_of_model` transports a cohomology-preservation result for Rg_* across derived models. `AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_qcqs` applies this to quasi-compact quasi-separated pushforward, obtaining Tag 08D5 (1) at the locally small model from the standard-model result, and `Stacks.Koszul.Truncation.derivedCategoryB_derivedPushforward_openComplement` specializes it to U ⟶ X, which is quasi-compact by the instance `Stacks.Koszul.Truncation.compactSpace_openComplement`. The single-degree criterion needs the one shift −q, but it still requires vanishing on U.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.1.10 | `compactSpace_openComplement` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
