# Criterion

Module `StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion`.

## Selected declarations

- `StacksRepresentableCFG.representable_iff` (theorem)
- `StacksRepresentableCFG.exists_map` (theorem)
- `StacksRepresentableCFG.representableBy_of_setoid_and_isoClassRepr` (definition)
- `StacksRepresentableCFG.sliceHomOfFiber_eq_of_iso` (theorem)
- `StacksRepresentableCFG.toOver` (definition)
- `StacksRepresentableCFG.EquivalenceOver` (inductive)
- `StacksRepresentableCFG.over_isFiberedInSetoids` (theorem)
- `StacksRepresentableCFG.sliceHomOfFiber_comp` (theorem)
- `StacksRepresentableCFG.isoClassEquivOfEquivalenceOver` (definition)
- `StacksRepresentableCFG.unitHom_isIso` (theorem)
- `StacksRepresentableCFG.IsoClass.mk` (definition)
- `StacksRepresentableCFG.unitHom` (definition)
- `StacksRepresentableCFG.MorphismOver.functor` (definition)
- `StacksRepresentableCFG.exists_lift_of_equivalenceOver` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.Slice`
- `StacksFrontier.CategoryTheory.FiberedInSetoids.Defs`
- `StacksFrontier.CategoryTheory.FibredOneMorphism`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/Criterion.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 107 · sga "7 VI 1.1(d)" "Object set of [X]" — `def IsoClass (p : 𝒮 ⥤ 𝒞) (U : 𝒞) : Type u :=`
- Line 158 · sga "4 VI 6.0" — `structure MorphismOver {𝒮 : Type u} [Category.{v} 𝒮] {𝒯 : Type w} [Category.{v''} 𝒯]`
- Line 611 · sga "4 I 6.5" "(ii)⇒(i)" · sga "4 I 6.5.2" "(ii), special case" — `lemma pfaithful {p : 𝒮 ⥤ 𝒞} (hset : p.IsFiberedInSetoids)`
- Line 622 · sga "4 I 6.5.2" "(ii), special case" — `lemma pfaithful_lift {p : 𝒮 ⥤ 𝒞} (hset : p.IsFiberedInSetoids)`
- Line 819 · sga "4 I 6.5" "(ii)⇒(iv), special case" — `noncomputable def representableBy_of_setoid_and_isoClassRepr {X : 𝒞}`
- Line 847 · sga "4 I 6.5" "(ii)⇔(iv), special case" — `theorem representable_iff (p : 𝒮 ⥤ 𝒞) :`
