# Vanishing of maps into localization objects

Module `StacksFrontier.RingTheory.LocalCohomology.BaseChange.Coreflection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.LocalCohomology.hom_eq_zero_of_localization`: let C be a category with zero morphisms, F : C ⥤ C a functor and η : 𝟭 ⟶ F a natural transformation with η at F(X) an isomorphism for every X. If F(T) is a zero object, every morphism g : T → F(X) is zero. By naturality, g followed by η at F(X) equals η at T followed by F(g), which is zero because η at T has zero target; then cancel the isomorphism η at F(X). No pretriangulated structure is used.

The module docstring announces the fibre construction of the coreflection along a finite family of idempotent localizations of a pretriangulated category and its transport along an exact functor; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BaseChange/Coreflection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.bijective_of_fiber`, `Stacks.LocalCohomology.exists_coreflection_transport`, `Stacks.LocalCohomology.exists_fiber_triangle`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
