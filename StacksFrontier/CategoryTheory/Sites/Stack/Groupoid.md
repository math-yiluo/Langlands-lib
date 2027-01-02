# Groupoid

Module `StacksFrontier.CategoryTheory.Sites.Stack.Groupoid`.

## Selected declarations

- `CategoryTheory.StackInGroupoids.twoHomEquivBasedNatTrans` (definition)
- `CategoryTheory.StackInGroupoids.bicategory` (definition)
- `CategoryTheory.StackInGroupoids.isFibredOneMorphism` (theorem)
- `CategoryTheory.StackInGroupoids.ofBasedStack` (definition)
- `CategoryTheory.StackInGroupoids` (inductive)
- `CategoryTheory.StackInGroupoids.homEquivBasedFunctor` (definition)
- `CategoryTheory.Functor.IsFibredOneMorphism.of_isFiberedInGroupoids` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.Sites.Stack.StackBridge`
- `StacksFrontier.CategoryTheory.Sites.Stack.TwoCategory`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Stack/Groupoid.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 126 · sga "4 XVIII 1.4.6" "more general" — `lemma of_isFiberedInGroupoids {p : 𝒳 ⥤ 𝒞} {q : 𝒴 ⥤ 𝒞} {G : 𝒳 ⥤ 𝒴}`
- Line 141 · stacks_fixed 02ZK "(1)" — `structure StackInGroupoids (𝒞 : Type u₁) [Category.{v₁} 𝒞] (J : GrothendieckTopology 𝒞) where`
