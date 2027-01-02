# Equivalence Over

Module `StacksFrontier.CategoryTheory.EquivalenceOver`.

A functor over `𝒞` preserving cartesian morphisms, a natural transformation whose components are
vertical, and an equivalence in the 2-category of categories fibred over `𝒞`.

## Selected declarations

- `CategoryTheory.NatTrans.IsOver.inv` (theorem)
- `CategoryTheory.IsFibredEquivalence` (inductive)
- `CategoryTheory.IsCartesianFunctorStrict` (inductive)
- `CategoryTheory.NatTrans.IsOver` (definition)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/EquivalenceOver.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 34 · sga "1 VI 5.2" — `structure IsCartesianFunctorStrict {𝒞 : Type*} [Category 𝒞]`
- Line 48 · sga "4 VI 6.0" — `def NatTrans.IsOver {𝒞 : Type*} [Category 𝒞]`
