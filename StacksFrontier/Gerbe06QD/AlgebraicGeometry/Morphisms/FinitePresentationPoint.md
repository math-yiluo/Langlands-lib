# Finite Presentation Point

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Morphisms.FinitePresentationPoint`.

A morphism of schemes is of finite presentation at a point if, on suitable affine
neighbourhoods of that point and its image, the induced ring map is of finite
presentation. It is locally of finite presentation when this holds at every point, and it
is of finite presentation when it is additionally quasi-compact and quasi-separated.

This companion imports `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.FinitePresentationAt` (definition)
- `AlgebraicGeometry.finitePresentation_isStableUnderBaseChange` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentationPoint.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 58 · ega "IV 1.4.2" "fin. presentation at x" — `public abbrev FinitePresentationAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=`
