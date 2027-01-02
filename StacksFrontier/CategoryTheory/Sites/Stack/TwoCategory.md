# Two Category

Module `StacksFrontier.CategoryTheory.Sites.Stack.TwoCategory`.

## Selected declarations

- `CategoryTheory.BasedStack.whiskerRight_comp` (theorem)
- `CategoryTheory.BasedStack.whiskerRight_id` (theorem)
- `CategoryTheory.BasedStack.id_whiskerRight` (theorem)
- `CategoryTheory.BasedStack.whisker_exchange` (theorem)
- `CategoryTheory.BasedStack.whiskerLeft_id` (theorem)
- `CategoryTheory.BasedStack.twoHomEquivBasedNatTrans` (definition)
- `CategoryTheory.BasedStack.categoryStruct` (definition)
- `CategoryTheory.BasedStack.bicategory` (definition)
- `CategoryTheory.BasedStack.whisker_assoc` (theorem)
- `CategoryTheory.BasedStack.Hom` (inductive)
- `CategoryTheory.BasedStack.homEquivBasedFunctor` (definition)
- `CategoryTheory.BasedStack.whiskerRight` (definition)
- `CategoryTheory.BasedStack.homCategory` (definition)
- `CategoryTheory.BasedStack.id_hom` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.FibredOneMorphism`
- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Stack/TwoCategory.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 66 · stacks_fixed 02ZG "(1)" — `structure BasedStack (𝒞 : Type u₁) [Category.{v₁} 𝒞] (J : GrothendieckTopology 𝒞) where`
- Line 82 · stacks_fixed 02ZG "(2)" — `structure Hom (𝒳 𝒴 : BasedStack.{v₁, v₂, u₁, u₂} 𝒞 J) where`
