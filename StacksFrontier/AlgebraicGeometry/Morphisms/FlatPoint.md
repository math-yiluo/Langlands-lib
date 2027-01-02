# Flat Point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FlatPoint`.

## Selected declarations

- `AlgebraicGeometry.FaithfullyFlat` (definition)
- `AlgebraicGeometry.isFlatAt_iff_flat_stalkMap` (theorem)
- `AlgebraicGeometry.flat_iff_forall_isFlatAt` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.RingedSpace.Flat`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Morphisms/FlatPoint.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 43 · add_to_stacks 01U3 "part (1)" AlgebraicGeometry.IsFlatAt
- Line 44 · add_to_stacks 01U3 "part (2)" AlgebraicGeometry.IsFlatOverAt
- Line 45 · add_to_stacks 01U3 "part (3)" AlgebraicGeometry.Flat
- Line 46 · add_to_sga "3 III 2.0" "partial" AlgebraicGeometry.Flat
- Line 47 · add_to_sga "7 VII 1.3.8" "flatness of p" AlgebraicGeometry.Flat
- Line 48 · add_to_ega "0 6.7.1" AlgebraicGeometry.Flat
- Line 49 · add_to_ega "IV 2.1.1" AlgebraicGeometry.Flat
- Line 50 · add_to_stacks 01U3 "part (4)" AlgebraicGeometry.IsFlatOver
- Line 51 · add_to_stacks 0253 "(1) `F` flat over `Y` at `x`, for a module `F` over a morphism `f`, applied as \   `IsFlatOverAt f.toLRSHom.toShHom F x` to any `F : X.Modules`" AlgebraicGeometry.IsFlatOverAt
- Line 53 · add_to_stacks 0253 "(2) `f` flat at `x`, applied as `IsFlatAt f.toLRSHom.toShHom x` · this is \   flatness of `f.stalkMap x` by `isFlatAt_iff_flat_stalkMap`" AlgebraicGeometry.IsFlatAt
- Line 55 · add_to_stacks 0253 "(3) `f` flat, Mathlib's affine-local definition · it is flatness at every \   point by `flat_iff_forall_isFlatAt`" AlgebraicGeometry.Flat
