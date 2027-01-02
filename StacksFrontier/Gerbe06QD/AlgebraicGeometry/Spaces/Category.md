# Category

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Category`.

`AlgebraicGeometry.AlgebraicSpaces` is an abbreviation for a
`CategoryTheory.ObjectProperty.FullSubcategory`, so the full-subcategory API — in particular
`CategoryTheory.ObjectProperty.homMk`, `CategoryTheory.ObjectProperty.hom_ext` and
`CategoryTheory.ObjectProperty.ι` — applies to its morphisms directly, and a morphism of
algebraic spaces is a morphism of the underlying presheaves.

This companion imports `StacksFrontier.AlgebraicGeometry.Spaces.Category` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.yonedaSpace` (definition)
- `AlgebraicGeometry.AlgebraicSpaces.isPullback_hom` (theorem)
- `AlgebraicGeometry.AlgebraicSpaces.hasPullbacks` (theorem)
- `AlgebraicGeometry.isAlgebraicSpace_yoneda` (theorem)
- `AlgebraicGeometry.Space.presheaf_etale_of_iso` (theorem)
- `CategoryTheory.Over.isInitialOfIsInitialLeft` (definition)
- `AlgebraicGeometry.presheaf_id_of_iso` (theorem)
- `AlgebraicGeometry.Space.representedAlgebraicSpace` (definition)
- `AlgebraicGeometry.isInitial_schemeBelow` (definition)
- `AlgebraicGeometry.SpacesOverSmallerBase` (definition)
- `AlgebraicGeometry.algebraicSpaceMap` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Spaces.Category`
- `StacksFrontier.AlgebraicGeometry.Topologies.ChangeOfSites.SliceAdjunction`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Basic`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.FibreProducts`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.Subcanonical`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Spaces/Category.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 287 · ega "I 2.2.7" — `private instance surjectiveIsStableUnderComposition : MorphismProperty.IsStableUnderComposition`
