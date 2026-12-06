# The affine base-change isomorphism for direct-image algebras

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.AffineBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `h : T → S` be a morphism of affine schemes and `X → S` an affine morphism. By `isPushout_appTop_pullback`, the global sections of `X ×_S T` are the pushout of those of `X` and of `T` over those of `S`. From this, and the description of morphisms out of a quasi-coherent algebra over an affine scheme by their global sections, `isPushout_pushforwardBaseChangeMap` shows that the direct image on `T` of the structure sheaf of `X ×_S T` is the pushout of `h⁻¹(X_* 𝒪_X)` and `𝒪_T` over `h⁻¹𝒪_S`, the square that defines pullback of algebras. Hence `isIso_baseChangeAlgebraHom_of_isAffine`: the canonical base-change map of algebras is an isomorphism (the base-change assertion of Stacks Tag 01SA for a morphism of affine schemes).

`algebraPullbackComp` identifies pullback of algebra sheaves along `j ≫ g` with pullback along `g` followed by pullback along `j`, by uniqueness of left adjoints. `isQuasicoherent_algebraPullback_of_isAffine`, Stacks Tag 01LX part (2) for a morphism of affine schemes, shows that the pullback of a quasi-coherent algebra along a morphism of affine schemes is quasi-coherent, by applying the isomorphism to the relative spectrum of the algebra.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/AffineBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.algebraPushforward_unitTop`, `Stacks.AffineAlgebraEquivalence.pushforward_map_app_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
