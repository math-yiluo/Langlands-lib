# Direct-image scalars and quasi-coherence

Module `StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Definitions and results

The namespace `Stacks.AlgebraicGeometry.AffineQcohPushforward` defines the direct image of a sheaf of rings R along a continuous map f (`pushforwardRing`) and the direct-image functor on modules with scalars in f_*R (`pushforwardModules`). The latter uses the identity map of f_*R, rather than a ring map from a different target sheaf.

For a scheme isomorphic to Spec R, `isQuasicoherent_unit_of_isoSpec` gives quasi-coherence of the structure sheaf as a module over itself by the tilde/global-sections comparison and transport along the isomorphism. The instance `isQuasicoherent_unit` proves the same for any scheme by checking it on affine opens.

For an affine morphism f : X ⟶ S and a quasi-coherent module M on X, `isQuasicoherent_restrictScalars_pushforward` shows that f_*M is quasi-coherent over 𝒪_S via the structure map 𝒪_S ⟶ f_*𝒪_X. With M = 𝒪_X it gives `isQuasicoherent_restrictScalars_pushforwardRing`, quasi-coherence of f_*𝒪_X as an 𝒪_S-module. Both apply the affine direct-image theorem for modules over the structure sheaves, using that restriction of scalars after `pushforwardModules` is the usual direct image by definition; the two equalities recording this, listed in the module docstring, are not in the file.

The result `isQuasicoherent_pushforwardModules_of_reflects` gives quasi-coherence over f_*𝒪_X only under the additional hypothesis that restriction of scalars along this structure map reflects quasi-coherence for every f_*𝒪_X-module. It uses, but does not prove, that reflection implication (Stacks Tag 0H88).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohPushforward/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules_unit`, `Stacks.AlgebraicGeometry.AffineQcohPushforward.restrictScalars_pushforwardModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
