# Presheaf Elements

Module `StacksFrontier.CategoryTheory.FiberedCategory.PresheafElements`.

## Selected declarations

- `CategoryTheory.PresheafOfCategories.discreteFiberEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.isoClassEquiv_naturality_univ` (theorem)
- `CategoryTheory.PresheafOfCategories.isoClassEquivUniv` (definition)
- `CategoryTheory.PresheafOfCategories.isFiberedInSetoids_discreteProjection` (theorem)
- `CategoryTheory.PresheafOfCategories.discreteFiberEquiv_eq_map_of_isHomLift` (theorem)
- `CategoryTheory.natTransEquivOfPointwiseEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection` (theorem)
- `CategoryTheory.PresheafOfCategories.discreteProjection` (definition)
- `CategoryTheory.PresheafOfCategories.isoClassEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.isoClassEquiv_naturality` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.FiberedInSetoids`
- `StacksFrontier.CategoryTheory.FiberedCategory.OfPresheaf`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Criterion`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/PresheafElements.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 115 · sga "4 I 8.3.2" · sga "6 I 6.6" · sga "7 VI 1.1(d)" "partial" — `abbrev discreteProjection (P : Cᵒᵖ ⥤ Type vC) := (presheafOfCategories (P ⋙ typeToCat)).p`
- Line 128 · sga "6 I 6.6" "partial" · sga "6 I 8.5" "partial" — `theorem isDiscrete_fiber_discreteProjection (P : Cᵒᵖ ⥤ Type vC) (U : C) :`
- Line 176 · sga "6 I 6.6" "partial" · sga "6 I 8.5" — `def discreteFiberEquiv (P : Cᵒᵖ ⥤ Type vC) (U : C) :`
- Line 191 · sga "6 I 6.6" "partial" — `theorem discreteFiberEquiv_eq_map_of_isHomLift (P : Cᵒᵖ ⥤ Type vC)`
