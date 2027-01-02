# Fibrewise

Module `StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise`.

The proofs use `CategoryTheory.Equivalence.essSurj_functor` (Stacks 02C3) and
`CategoryTheory.Functor.IsEquivalence.mk` (Stacks 05SG).

## Selected declarations

- `CategoryTheory.Functor.IsFiberedInGroupoids.faithful_iff_forall_fiber` (theorem)
- `CategoryTheory.Functor.quasiInverseOfChoiceCounitIso` (definition)
- `CategoryTheory.Functor.map_eq_of_comp_eq` (theorem)
- `CategoryTheory.Functor.Fiber.fiberInclusion_map_mapOfComp_map` (theorem)
- `CategoryTheory.Functor.quasiInverseOfChoiceCounitIso_hom_app` (theorem)
- `CategoryTheory.Functor.map_quasiInverseOfChoiceUnitIso_hom_app` (theorem)
- `CategoryTheory.Functor.IsFiberedInGroupoids.full_and_faithful_iff_forall_fiber` (theorem)
- `CategoryTheory.Functor.map_quasiInverseOfChoice_map` (theorem)
- `CategoryTheory.Functor.quasiInverseOfChoice` (definition)
- `CategoryTheory.Functor.quasiInverseOfChoiceUnitIso` (definition)
- `CategoryTheory.Functor.Fiber.fiberInclusion_obj_mapOfComp_obj` (theorem)
- `CategoryTheory.Functor.isHomLift_map_iff_of_comp_eq` (theorem)
- `CategoryTheory.Functor.IsFiberedInGroupoids.exists_iso_lift` (theorem)
- `CategoryTheory.Functor.Fiber.mapOfComp` (definition)

## Local dependencies

- `StacksCore.CategoryTheory.FiberedInGroupoidsEquiv`
- `StacksCore.Tactic.StacksAttribute`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedInGroupoids/Fibrewise.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 211 · sga "1 VI 6.10" "fibred in groupoids" — `theorem IsFiberedInGroupoids.faithful_iff_forall_fiber (p : S ⥤ C) (p' : S' ⥤ C)`
- Line 220 · sga "1 VI 6.10" "fibred in groupoids" — `theorem IsFiberedInGroupoids.full_and_faithful_iff_forall_fiber (p : S ⥤ C) (p' : S' ⥤ C)`
- Line 283 · sga "1 VI 6.10" "fibred in groupoids" · sga "1 VI 4.2" "(iii)" — `theorem IsFiberedInGroupoids.isEquivalence_iff_forall_fiber (p : S ⥤ C) (p' : S' ⥤ C)`
