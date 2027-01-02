# Strictification

Module `StacksFrontier.CategoryTheory.FiberedCategory.Strictification`.

## Selected declarations

- `CategoryTheory.Functor.toSplit_comp_forget` (theorem)
- `CategoryTheory.Functor.SplitFiber.restrictHom_id` (theorem)
- `CategoryTheory.Functor.IsFibredEquivalenceOver` (inductive)
- `CategoryTheory.Functor.pullbackFiberProj_fac` (theorem)
- `CategoryTheory.Functor.isHomLift_of_isHomLift_map` (theorem)
- `CategoryTheory.Functor.SplitFiber.restrictHom_fac` (theorem)
- `CategoryTheory.Functor.morSplitEquiv_morRestrict` (theorem)
- `CategoryTheory.Functor.SplitFiber.restrict_obj` (theorem)
- `CategoryTheory.Functor.toSplitHom_fac` (theorem)
- `CategoryTheory.Functor.toSplit_map_base` (theorem)
- `CategoryTheory.Functor.isFibredEquivalenceOver_of_fullyFaithful` (theorem)
- `CategoryTheory.Functor.toSplitHom_uniq` (theorem)
- `CategoryTheory.Functor.SplitFiber.isGroupoid` (theorem)
- `CategoryTheory.Functor.SplitFiber.restrictHom_comp_pullbackFiberProj` (theorem)

## Local dependencies

- `StacksCore.CategoryTheory.FiberedInGroupoidsEquiv`
- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.Split`
- `StacksFrontier.CategoryTheory.FibredOneMorphism`
- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/Strictification.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 203 · sga "1 VI 5.3" "(i)" — `lemma isStronglyCartesian_map {q : 𝒴 ⥤ 𝒞} (G : 𝒳 ⥤ 𝒴) [G.Full] [G.Faithful]`
- Line 815 · sga "1 VI 6.12" "special case" — `instance isIso_pullbackMap_id {T : 𝒞} (y : p.Fiber T) :`
