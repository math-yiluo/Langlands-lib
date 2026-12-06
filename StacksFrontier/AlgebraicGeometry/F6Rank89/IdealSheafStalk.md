# Stalks of ideal sheaves and local rings of schemes

Module `StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf `I` on a scheme `X`, `AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support` says that `Iₓ` is the unit ideal exactly at points outside its support. On an affine neighborhood, membership of a germ in the maximal ideal is failure of its basic open to contain the point; this identifies containment of `Iₓ` in the maximal ideal with membership in the support.

For a closed point `x`, `AlgebraicGeometry.vanishingIdeal_singleton_eq_ker` identifies the ideal sheaf of its reduced singleton with the kernel of `Spec κ(x) → X`. The image of the unique point is the singleton and the source has zero nilradical. On an affine open containing `x`, the ideal is the corresponding prime (`vanishingIdeal_singleton_ideal`); localizing there shows that its stalk at `x` is the maximal ideal (`AlgebraicGeometry.IdealSheafData.stalk_vanishingIdeal_singleton`).

`AlgebraicGeometry.isIso_stalkMap_of_flat_preimmersion` proves that a flat preimmersion is an isomorphism on local rings: preimmersion gives surjectivity and faithful flatness of a flat local map gives injectivity. In any category with pullbacks, `isIso_pullback_snd_of_factorization` shows that if `B → T` factors through a monomorphism `A → T`, then `A ×_T B → B` is invertible. The factorization gives a section and monicity gives the inverse identity.

`AlgebraicGeometry.isRegular_of_stalks` proves regularity in the library’s sense (`StacksIsRegular`) for a locally Noetherian scheme with regular local rings. `isRegular_of_iso` transports regularity from a regular scheme Y to a locally Noetherian scheme X isomorphic to it, using the isomorphisms on local rings.

The module docstring also announces monotonicity of the stalk, the stalk of the kernel of a closed immersion, the inverse image of the ideal of a closed point along `X.fromSpecStalk x`, and that this morphism is flat and a monomorphism; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/F6Rank89/IdealSheafStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion`, `AlgebraicGeometry.IdealSheafData.stalk_mono`, `AlgebraicGeometry.Scheme.ker_SpecMap`, `AlgebraicGeometry.exists_comapIso_of_isPullback_of_factorization`, `AlgebraicGeometry.exists_factor_fromSpecStalk_of_vanishingIdeal_singleton`, `AlgebraicGeometry.ker_comap_of_factorization`, `AlgebraicGeometry.vanishingIdeal_singleton_comap_fromSpecStalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
