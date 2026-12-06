# Descending a flat morphism equipped with a section

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GeneralizationModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a cofiltered, essentially small system of affine schemes with affine transitions have a chosen limit. A morphism of finite presentation over that limit equipped with a section admits a model and section at one stage (private `exists_section_model`). Finite-presentation descent (Tag 01ZM) provides the model; descent for morphisms in `Over` gives, at a later stage, a morphism over the base from the base itself, hence a section, whose base change is the given section.

If the original morphism is also flat, `exists_flat_section_model_of_isLimit` passes to a later stage where, by flatness descent (Tag 04AI), the model is flat and of finite presentation with a section, the original morphism is its base change in a cartesian square, and the given section is the base change of the model's section. The lemmas `isPullback_of_iso_overPullback`, `flat_overPullback_map_left_iff`, `isIso_overPullback_obj_hom` and `left_eq_of_isIso_hom` translate between `Over.pullback` and cartesian squares.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GeneralizationModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
