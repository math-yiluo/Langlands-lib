# Presheaf Fibred Category

Module `StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategory`.

Let `S` be a scheme contained in a big fppf site `B`. A set-valued presheaf on the big fppf
site of `S` becomes a presheaf of groupoids by regarding each of its values as a discrete
groupoid, and hence a category fibred in groupoids over that site, with discrete fibres. A
map of presheaves induces a 1-morphism between the attached categories, given on objects by
applying the map in the fibre.

## Selected declarations

- `AlgebraicGeometry.Stack.section_eq_of_obj_eq` (theorem)
- `AlgebraicGeometry.Stack.hom_ext_of_section` (theorem)
- `AlgebraicGeometry.Stack.subsingleton_hom₂` (theorem)
- `AlgebraicGeometry.Stack.associatedMap_obj` (theorem)
- `AlgebraicGeometry.Stack.hom_ext_of_obj` (theorem)
- `AlgebraicGeometry.Stack.hom_eq_of_hom₂` (theorem)
- `AlgebraicGeometry.Stack.obj_eq_mk_section` (theorem)
- `AlgebraicGeometry.Stack.associatedMap_comp` (theorem)
- `AlgebraicGeometry.Stack.fibredCategory` (definition)
- `AlgebraicGeometry.Stack.associatedMap` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.CategoryTheory.FiberedCategory.ElementsSectionIso`
- `StacksFrontier.CategoryTheory.FiberedCategory.IsoOver`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.DiscretePresheaf`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.OfPresheaf`
- `StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Stacks/PresheafFibredCategory.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
