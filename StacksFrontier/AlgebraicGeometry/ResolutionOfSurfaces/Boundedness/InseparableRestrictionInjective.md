# Detecting first cohomology after restriction to an open

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableRestrictionInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `π : Y ⟶ X` be finite surjective between integral schemes, `X` normal, with `K(X)` of prime characteristic `p` and the `p`-th power of every element of `K(Y)` coming from `K(X)`. For a nonempty open `j : U → X`, set `ℳ = π_* 𝒪_Y`, considered as an abelian sheaf (`pushforwardUnitAb`). For `Y` normal, `AlgebraicGeometry.SeparableGoUp.isPullback_frobeniusHom` says that the square formed by `ℳ ⟶ j_* j⁻¹ ℳ` over `𝒪_X ⟶ j_* j⁻¹ 𝒪_X`, with vertical arrows the `p`-th power maps, is a pullback.

`CategoryTheory.Sheaf.isPullback_of_forall_app` tests the pullback by joint injectivity and lifting of compatible pairs on each open. Here equality of sections is detected at the generic point, while a section over `π⁻¹(W ∩ U)` whose `p`-th power comes from `W` is integral over every stalk of `Y` on `π⁻¹ W`, hence extends by normality (`exists_extend_of_frobeniusApp_eq`). `mono_rightDerived_one_toRestrictExtend` then gives injectivity of `H¹(X, ℳ) ⟶ H¹(X, j_* j⁻¹ ℳ)` (right derived functors of global sections) if `H¹(X, 𝒪_X) = 0` and `Γ(X, 𝒪_X) ⟶ Γ(U, 𝒪_X)` is surjective, by the derived-functor pullback criterion `Stacks.DerivedIndexing.mono_rightDerived_one_map_of_isPullback`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableRestrictionInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
