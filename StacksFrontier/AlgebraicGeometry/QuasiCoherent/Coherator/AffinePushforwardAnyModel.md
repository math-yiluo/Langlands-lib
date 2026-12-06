# Affine derived pushforward in an arbitrary derived-category model

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffinePushforwardAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be an affine morphism of schemes. Two results are stated with no derived category in them. `quasiIso_modulePushforward_map_of_isAffineHom`: if `K` is a complex of quasi-coherent modules (no boundedness assumed) and `s : K ⟶ I` a quasi-isomorphism into a K-injective complex, then `f_*s` is a quasi-isomorphism. `isQuasicoherent_homology_modulePushforward_of_isAffineHom`: if `K` has quasi-coherent cohomology sheaves, so does `f_*I`. Both are proved at the standard model of the derived categories, from the corresponding statements about the derived direct image there and the K-injective criterion of Tag 070K, translated into statements about complexes by `Stacks.SmallDerivedCategory.isIso_mapHomotopyCategoryCompQh_map_quotient_map_iff` and `mapHomotopyCategoryCompQhFactors`.

At an arbitrary choice of derived categories (`AnyModel`), with modules spelled `SheafOfModules X.ringCatSheaf` (`pushforwardSheafOfModules`), the existence of K-injective resolutions (`exists_quasiIso_isKInjective_ringCatSheaf`) gives a pointwise right derived functor `AnyModel.derivedPushforward` with comparison `AnyModel.derivedPushforwardUnit`, invertible at K-injective complexes; `AnyModel.derivedPushforwardObjIso` identifies `Rf_*K` with the class of `f_*I`. Reading the two results back gives `AnyModel.isIso_derivedPushforwardUnit_app_of_isAffineHom` (`f_*K ⟶ Rf_*K` is invertible for a complex of quasi-coherent modules) and `AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom` (`Rf_*` preserves quasi-coherent cohomology): the affine cases of Tag 0G9N and part (1) of Tag 08D5.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
