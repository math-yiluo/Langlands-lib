# Relative Inertia

Module `StacksFrontier.CategoryTheory.RelativeInertia`.

Facts about the canonical relative inertia `CategoryTheory.RelativeInertia` (Stacks 034I)
that the promoted file does not carry, collected here once so that the Section 4.34 results
(Stacks 034H, 04Z6) and the inertia of a stack (Stacks 036Y) do not each keep a copy.

## Selected declarations

- `CategoryTheory.RelativeInertiaHom.eqToHom_hom` (theorem)
- `CategoryTheory.RelativeInertia.obj_ext` (theorem)
- `CategoryTheory.RelativeInertia.fiber_isThin_of_π_full` (theorem)
- `CategoryTheory.RelativeInertia.neutralSection_obj_obj` (theorem)
- `CategoryTheory.RelativeInertia.neutralSection_comp_relativeInertiaStruct` (theorem)
- `CategoryTheory.RelativeInertia.isHomLift_π_comp_iff` (theorem)
- `CategoryTheory.RelativeInertia.neutralSection_comp_π` (theorem)
- `CategoryTheory.RelativeInertia.auto_eq_id_of_fiber_isThin` (theorem)
- `CategoryTheory.RelativeInertia.neutralSection_obj_auto` (theorem)
- `CategoryTheory.RelativeInertia.π_full_of_fiber_isThin` (theorem)
- `CategoryTheory.RelativeInertia.isFibered` (theorem)
- `CategoryTheory.RelativeInertia.neutralSection` (definition)
- `CategoryTheory.RelativeInertia.neutralSection_map_hom` (theorem)
- `CategoryTheory.RelativeInertia.π_faithful` (theorem)

## Local dependencies

- `StacksCore.CategoryTheory.Inertia`
- `StacksFrontier.CategoryTheory.FibredOneMorphism`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/RelativeInertia.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
