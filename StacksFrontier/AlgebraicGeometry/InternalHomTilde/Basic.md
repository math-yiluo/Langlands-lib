# Global internal Hom between associated sheaves on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.InternalHomTilde.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and R-modules M and N, the file identifies the global sections of an internal Hom `H : SheafHom (Spec.structureSheaf R) (tilde M) (tilde N)` with `M ⟶ N`, with no finiteness hypothesis on M. This is the global-sections part of Stacks Tag 01I8 (3).

`isEquivalence_modulesPullback_of_iso` shows that pullback of sheaves of modules along an isomorphism of schemes is an equivalence. Applied to `X.topIso`, it gives `fullyFaithfulOverFunctorTop`: restriction of sheaves of modules to the open ⊤ is fully faithful. Composing with the full faithfulness of `tilde.functor R` gives `fullyFaithfulTildeOverTop`, and `tildeOverTop_map_add` says that this composite is additive on morphisms.

`sheafHomTildeΓEquiv` is the additive equivalence from the sections of `H.obj` over ⊤ to `M ⟶ N`: `H.sectionsEquiv ⊤` sends a section to a morphism M~|⊤ ⟶ N~|⊤, which is the image of a unique map M ⟶ N. `sheafHomTildeΓLinearEquiv` upgrades it to an R-linear equivalence `(moduleSpecΓFunctor.obj H.obj) ≃ₗ[R] (M ⟶ N)`. The scalar compatibility is checked at each point y of each open W: the image of r acts there as `LocalizedModule.mk r 1`, and `localizationsComapFun_smul` says that the map of localizations induced by r • g is this scalar times the map induced by g.

Finally, `tilde_adjunction_unit_map_counit` records that the unit of the adjunction between `tilde` and global sections, followed by the global sections of the transpose of g : M ⟶ Γ(Q), gives back g.

The sheaf-level identification of the internal Hom with the sheaf associated to Hom_R(M, N), which needs quasi-coherence of the internal Hom, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomTilde/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.InternalHomTildeIso'`, `AlgebraicGeometry.InternalHomTildeIso'.ctorIdx`, `AlgebraicGeometry.InternalHomTildeIso'.inv_app_toOpen`, `AlgebraicGeometry.InternalHomTildeIso'.iso`, `AlgebraicGeometry.InternalHomTildeIso'.mk`, `AlgebraicGeometry.internalHomTildeIsoOfQuasicoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
