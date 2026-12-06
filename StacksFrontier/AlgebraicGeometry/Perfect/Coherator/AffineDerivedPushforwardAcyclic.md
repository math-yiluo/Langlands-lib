# Affine derived pushforward on quasi-coherent terms

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.AffineDerivedPushforwardAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be an affine morphism of schemes (`IsAffineHom f`) and let `(RF, α)` be any right derived functor of the pushforward `f_*` with respect to quasi-isomorphisms, from `DerivedCategory X.Modules` to `DerivedCategory Y.Modules`. For a cochain complex `K` of `𝒪_X`-modules, not assumed bounded, all of whose terms are quasi-coherent, `AlgebraicGeometry.affineRightDerivedPushforward_unit_isIso` states that the component of `α` at `K`, the comparison from the degreewise pushforward `f_* K` to `RF(K)`, is an isomorphism.

The proof applies `isIso_to_rightDerived_of_termwise_acyclic` (Stacks Tag 0G9N), with `rightAcyclic_pushforward_of_isQuasicoherent` (Stacks Tag 01XC) giving that every term of `K` is acyclic for `f_*`. Since `(RF, α)` is an arbitrary model, the statement does not depend on a construction of `Rf_*`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/AffineDerivedPushforwardAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
