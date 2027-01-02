# Sieve Descent Datum

Module `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.SieveDescentDatum`.

## Selected declarations

- `CategoryTheory.Functor.HasEffectiveDescent` (definition)
- `CategoryTheory.Functor.SieveDescentDatum.iso_self` (theorem)
- `CategoryTheory.Functor.SieveDescentDatum.iso_symm` (theorem)
- `CategoryTheory.Functor.SieveDescentDatum.IsEffective` (definition)
- `CategoryTheory.Functor.SieveDescentDatum` (inductive)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.Sites.Descent.IsStack.MorPresheaf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/Sites/Descent/IsStack/SieveDescentDatum.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 60 · stacks_fixed 026B "(1), sieve-indexed, with no chosen fibre products `U i ×_U U j`" · sga "3 IV 2.1" "descent datum" · sga "4½ Arcata 1.4.4" — `structure SieveDescentDatum (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {U : 𝒮} (R : Sieve U) where`
- Line 113 · sga "3 IV 3.5.1" — `def IsEffective : Prop :=`
