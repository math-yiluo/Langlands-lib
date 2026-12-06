# Universal property of a coreflection counit

Module `StacksFrontier.RingTheory.LocalCohomology.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.LocalCohomology.counit_bijective`: let P be a property of objects of a category C, ι : P.FullSubcategory ⥤ C the inclusion `P.ι`, and Γ a right adjoint of ι (adjunction `adj : P.ι ⊣ Γ`). For every object Z of C and W of the subcategory, composition with the counit ιΓZ → Z is a bijection from the morphisms ιW → ιΓZ to the morphisms ιW → Z. The proof identifies this map with the full faithfulness of ι followed by the inverse of the adjunction's hom-equivalence.

The module docstring announces the base change of local cohomology, RΓ_Z(K) ⊗ᴸ_A B ≅ RΓ_Y(K ⊗ᴸ_A B), and the comparison of coreflections behind it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.coreflectionBaseChange`, `Stacks.LocalCohomology.coreflectionBaseChangeApp`, `Stacks.LocalCohomology.coreflectionBaseChangeApp_counit`, `Stacks.LocalCohomology.coreflectionBaseChangeIso`, `Stacks.LocalCohomology.coreflectionBaseChange_app_isIso`, `Stacks.LocalCohomology.exists_iso_over_of_universal`, `Stacks.LocalCohomology.localCohomologyBaseChangeIso`, `Stacks.LocalCohomology.universal_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
