# Presheaf Elements Equivalence

Module `StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence`.

Let `C` be a category and let `G`, `F` be presheaves of sets on `C`, possibly with values in
different universes. Their categories of elements (Stacks 02XV applied to the presheaves of
discrete categories `G ⋙ typeToCat`, `F ⋙ typeToCat`) are equivalent in the 2-category of
categories over `C` exactly when `G` and `F` become isomorphic after both are lifted to a common
value universe.

## Selected declarations

- `CategoryTheory.PresheafOfCategories.PointwiseEquiv.symm` (definition)
- `CategoryTheory.PresheafOfCategories.PointwiseEquiv` (inductive)
- `CategoryTheory.PresheafOfCategories.PointwiseEquiv.ofUliftIso` (definition)
- `CategoryTheory.PresheafOfCategories.nonempty_equivalenceOver_iff` (theorem)
- `CategoryTheory.PresheafOfCategories.mapElements_obj_base` (theorem)
- `CategoryTheory.PresheafOfCategories.equivalenceOverOfPointwiseEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.fiberFunctorOfComp` (definition)
- `CategoryTheory.PresheafOfCategories.isHomLift_map_of_comp` (theorem)
- `CategoryTheory.PresheafOfCategories.PointwiseEquiv.symm_equiv` (theorem)
- `CategoryTheory.PresheafOfCategories.PointwiseEquiv.toUliftIso` (definition)
- `CategoryTheory.PresheafOfCategories.elementsFiberEquiv` (definition)
- `CategoryTheory.PresheafOfCategories.elementsFiberEquiv_map_of_isHomLift` (theorem)
- `CategoryTheory.PresheafOfCategories.pointwiseEquivOfEquivalenceOver` (definition)
- `CategoryTheory.PresheafOfCategories.mapElements` (definition)

## Local dependencies

- `StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/CategoryTheory/FiberedCategory/PresheafElementsEquivalence.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
