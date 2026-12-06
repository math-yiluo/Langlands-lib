# Inverse and direct image of sheaves of rings as adjoint functors

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of topoi `f : Sh(C) ⟶ Sh(D)`, the library already has the inverse image `f⁻¹O` and direct image `f_*O` of a sheaf of rings and the maps `ringUnit : O ⟶ f_*f⁻¹O`, `ringCounit : f⁻¹f_*O ⟶ O`, on objects only. The file makes both constructions functorial in the sheaf of rings and proves that `f⁻¹ ⊣ f_*` on sheaves of rings, with these maps as unit and counit. It also compares the inverse image along a continuous functor of sites with restriction.

## Main definitions and results

- `ringAddHom_comp_ringSheafMap` and siblings: a morphism of sheaves of rings intertwines the addition, multiplication, zero and one morphisms of the underlying sheaves of sets.
- `Sheaf.ringObjMap a P`: for `a : R ⟶ R'` and `P` a finite-product-preserving functor from sheaves of types to types, the ring homomorphism between the transported rings `P(R)` and `P(R')`.
- `pullbackRingSheafMap J Φ a` and `pullbackRingSheafFunctor J Φ`: the inverse image of a morphism of sheaves of rings along a finite-product-preserving functor `Φ` of sheaves of sets, and the resulting functor. The map is defined on sections using the action of `Φ` on the underlying set-sheaf map.
- `restrictionRingIso J K G O`: for a continuous functor `G : C ⥤ D`, the inverse image of `O` along restriction of sheaves of sets is isomorphic to the restriction of `O` as a sheaf of rings, the identity on underlying sheaves of sets, naturally in `O` (`restrictionRingIso_naturality`).
- `inverseImageRingFunctor f`, `pushforwardRingFunctor f`: the two functors; `ringUnitNatTrans`, `ringCounitNatTrans`: unit and counit as natural transformations.
- `ringImageAdjunction f : inverseImageRingFunctor f ⊣ pushforwardRingFunctor f`, with its components identified by `ringImageAdjunction_unit_app` and `ringImageAdjunction_counit_app`.

## Proofs

The naturality of unit and counit and the triangle identities are checked after applying the faithful functor `sheafCompose (forget RingCat)`, where they become the corresponding equations for `f⁻¹ ⊣ f_*` on sheaves of sets. The adjunction is built with `Adjunction.mkOfUnitCounit`, so its unit and counit are literally `ringUnit` and `ringCounit`.

## Watch for

- The rings are not assumed commutative.
- `HasSheafCompose (forget RingCat)` on each site is assumed, not derived.
- In the comparison with restriction both sites take sections in the same universe `ww`.
- The module docstring also announces the formulas φ ↦ `ringUnit` ≫ f_*φ and ψ ↦ f⁻¹ψ ≫ `ringCounit` for the bijection of the adjunction; they are not in the file.

## References

Tag 00YV (the ring-level adjunction, here obtained directly rather than from that tag), Tag 03D2 and Tag 04IX; the comments also name Tag 03AD and Tag 03D1.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposRingImageAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 25 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ToposPullback.ringSheafMap_pullbackRingSheafMap`, `Stacks.Sheaves.ToposPushforward.ringImageAdjunction_homEquiv_apply`, `Stacks.Sheaves.ToposPushforward.ringImageAdjunction_homEquiv_symm_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
