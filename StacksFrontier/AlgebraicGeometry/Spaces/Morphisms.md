# Morphisms

Module `StacksFrontier.AlgebraicGeometry.Spaces.Morphisms`.

A subfunctor of an algebraic space is an open, closed or locally closed subspace when it
is itself an algebraic space and its inclusion is an immersion of the corresponding kind.

## Selected declarations

- `AlgebraicGeometry.Space.IsQuasiCompact` (definition)
- `AlgebraicGeometry.Space.IsImmersion` (definition)
- `AlgebraicGeometry.Space.IsEtale` (definition)
- `AlgebraicGeometry.Space.IsOpenImmersion` (definition)
- `AlgebraicGeometry.Space.HoldsOnSurjectiveEtaleChart` (definition)
- `AlgebraicGeometry.Space.IsOpenSubspace` (definition)
- `AlgebraicGeometry.Space.closedImmersionPresheafProperty` (definition)
- `AlgebraicGeometry.Space.IsQuasiCompactSpace` (definition)
- `AlgebraicGeometry.Space.IsLocallySeparated` (definition)
- `AlgebraicGeometry.Space.mono_of_isOpenImmersion` (theorem)
- `AlgebraicGeometry.Space.IsSeparated` (definition)
- `AlgebraicGeometry.Space.IsClosedSubspace` (definition)
- `AlgebraicGeometry.Space.immersionPresheafProperty` (definition)
- `AlgebraicGeometry.Space.IsClosedImmersion` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Basic`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Spaces/Morphisms.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 278 · ega "I 5.4.1" — `abbrev IsSeparated (f : F ⟶ G) : Prop :=`
- Line 290 · ega "IV 1.2.1" · sga "4 VI 1.7" "quasi-separated" — `abbrev IsQuasiSeparated (f : F ⟶ G) : Prop :=`
- Line 303 · add_to_stacks 0260 CategoryTheory.NatTrans
- Line 304 · add_to_sga "3 I 1.1" CategoryTheory.NatTrans
- Line 305 · add_to_sga "3 I 2.1.1" "more general" CategoryTheory.NatTrans
- Line 306 · add_to_sga "3 VIIB 2.3.2" "definition of Hom_k-Gr(G" CategoryTheory.NatTrans
- Line 307 · add_to_sga "4 I 1.1.1" CategoryTheory.NatTrans
- Line 308 · add_to_sga "4 I 4.3" CategoryTheory.NatTrans
- Line 309 · add_to_ega "0 3.1.4" CategoryTheory.NatTrans
- Line 310 · add_to_ega "0 3.2.3" "more general" CategoryTheory.NatTrans
- Line 311 · add_to_ega "0 8.1.3" CategoryTheory.NatTrans
- Line 312 · add_to_ega "0 8.2.1" CategoryTheory.NatTrans
- Line 313 · add_to_stacks 0260 CategoryTheory.Functor.category
- Line 314 · add_to_sga "4 I 1.1.1" CategoryTheory.Functor.category
