# Fibered In Setoids

Module `StacksFrontier.CategoryTheory.FiberedCategory.FiberedInSetoids`.

## Selected declarations

- `CategoryTheory.Functor.fiberPresheafIsoIsoClassPresheaf` (definition)
- `CategoryTheory.Functor.isoClassMk` (definition)
- `CategoryTheory.Functor.isoClassPresheaf_map_isoClassMk` (theorem)
- `CategoryTheory.Functor.isoClassLiftFunctor_map` (theorem)
- `CategoryTheory.Functor.fiberPresheaf` (definition)
- `CategoryTheory.Functor.isoClassMapOfCompEq_eq_of_twoIso` (theorem)
- `CategoryTheory.Functor.twoFibreProductIsoClassMap` (definition)
- `CategoryTheory.Functor.isoClassMk_twoFibreProduct_compat` (theorem)
- `CategoryTheory.Functor.twoFibreProductIsoClassMap_injective` (theorem)
- `CategoryTheory.Functor.exists_isHomLift_isoClassLiftFiber` (theorem)
- `CategoryTheory.Functor.isoClassMk_eq_pullbackFiber_of_isCartesian` (theorem)
- `CategoryTheory.Functor.isFibredOneMorphism_of_isFiberedInGroupoids` (theorem)
- `CategoryTheory.Functor.isoClassMkEquiv` (definition)
- `CategoryTheory.Functor.isHomLift_iso_twoFibreProductFiber` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.TwoFibreProduct`
- `StacksFrontier.CategoryTheory.FiberedInSetoids.Defs`
- `StacksFrontier.CategoryTheory.Sites.Stack.TwoFibreProductMorPresheafMap`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/FiberedInSetoids.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 96 · sga "4 I 6.5.2" "(ii)" — `lemma hom_unique_of_fiber_isThin (p : 𝒮 ⥤ 𝒞) [p.IsFibered] {R T : 𝒞} (f : R ⟶ T)`
- Line 285 · sga "4 XVIII 1.4.6" "more general" — `lemma isFibredOneMorphism_of_isFiberedInGroupoids (hq : q.IsFiberedInGroupoids) {G : 𝒮 ⥤ 𝒯}`
