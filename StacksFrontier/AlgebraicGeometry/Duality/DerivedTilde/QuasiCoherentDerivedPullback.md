# Derived pullback preserves quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes f : X ⟶ Y, `isQuasicoherent_homology_derivedPullback'` proves that derived pullback takes objects with quasi-coherent cohomology to objects with quasi-coherent cohomology. The abbreviation `quasiCoherentDerivedPullback'` packages the resulting functor D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X). It is `isQuasicoherent_homology_derivedPullback` with that theorem's hypothesis `hess`, essential surjectivity of derived sheafification over every ring, discharged.

## Main comparisons and proof

- `derivedPullbackCompIso` compares successive derived pullbacks with derived pullback along the composite. When module pullback is exact, `derivedPullbackMapDerivedIso` compares derived pullback with the functor induced termwise, and `homologyDerivedPullbackIso` identifies its cohomology with ordinary pullback of cohomology. In this case quasi-coherence follows from its preservation by ordinary pullback.
- Over spectra, `isQuasicoherent_homology_derivedPullback_specMap` uses essential surjectivity of derived sheafification to express the source object as a sheafified complex of modules. The affine comparison, proved separately, identifies its derived pullback with sheafification of derived extension of scalars. This gives quasi-coherent cohomology on the target spectrum and transports to any morphism between affine schemes.
- For general f, `isQuasicoherent_pullback_homology_derivedPullback_of_isAffineOpen` treats affine opens U ⊆ X and V ⊆ Y with U mapping into V. Open restriction is exact, and the composition comparison identifies the cohomology on U with the calculation for U ⟶ V. Quasi-coherence is local, giving the global result. The equivalence of derived sheafification on affines (Tag 06Z0) supplies the essential-surjectivity hypothesis in the final theorem.

## Watch for

The file proves Tag 08DW(1) at the locally small derived-category model. The module docstring also describes complex-level and arbitrary-model statements; neither is proved here. The affine comparison for part (2) enters as an imported result. The last row of the table records the tag for that comparison square, `AlgebraicGeometry.affinePullbackComparison`, a declaration of the imported module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffinePullbackComparison`; no command of this file attaches the tag, and the normalisation lemma that the module docstring names beside it is absent.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DW](https://stacks.math.columbia.edu/tag/08DW) | `isQuasicoherent_homology_derivedPullback'` | part (1): derived pullback preserves quasi-coherence of cohomology |
| [08DW](https://stacks.math.columbia.edu/tag/08DW) | `quasiCoherentDerivedPullback'` | part (1): the restriction D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X) of derived pullback |
| [08DW](https://stacks.math.columbia.edu/tag/08DW) | `AlgebraicGeometry.affinePullbackComparison` | part (2): the affine comparison square Lf^*(M̃^•) ≅ (S ⊗ᴸ_R M^•)~ |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.isQuasicoherent_homology_derivedPullback_anyModel`, `Stacks.Duality.isQuasicoherent_homology_modulePullback_of_kFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
