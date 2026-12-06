# Local finite generation and sections of finite free sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of modules on a ringed site, `Stacks.SheafOfModules.GeneratesLocally` says that sections indexed by a finite type over `U` generate locally: every section over `V → U` is, on a covering sieve of `V`, a linear combination of their restrictions. Reindexing by a bijection preserves this property (`generatesLocally_comp_equiv`). `IsFiniteTypeSections` asks for a family covering the site, indexed in the object universe, whose members each have finitely many such generators.

For a morphism from a finite free sheaf of modules, `app_eq_sum_smul_freeCoord` computes its value on a section by multiplying the coordinates of that section by the images of the free generators and summing. The proof uses the expansion of a free section in its coordinates and the section formula for the coproduct inclusions. `exists_eq_sum_smul_freeHomEquiv` gives the resulting existence of coefficients without assuming decidable equality on the index type.

An epimorphism `free(I) ⟶ M|_U` on a slice, with finite `I`, gives local generators over `U` (`generatesLocally_of_epi`): sections lift locally along the epimorphism, and the coordinate formula applies to each lift. Consequently Mathlib's finite-type condition implies the section condition (`isFiniteTypeSections_of_isFiniteType`).

## Watch for

Only the implication to the section condition is proved. The presheaf definitions permit independent ring and module universes. The coordinate computation uses weak sheafification of abelian groups and locally bijective weak equivalences on the given site; the implication uses sheafification and locally bijective weak equivalences on each slice, with the module sections in the ring universe.

References: Stacks Project, Tags 03DL and 01B4.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSheafSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 10 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.epi_freeHomEquiv_symm_mkOver`, `Stacks.SheafOfModules.exists_eq_sum_smul_freeSection`, `Stacks.SheafOfModules.freeSection_eval`, `Stacks.SheafOfModules.generatesLocally_of_app_surjective`, `Stacks.SheafOfModules.isFiniteTypeSections_of_app_surjective`, `Stacks.SheafOfModules.isFiniteTypeSections_of_iso`, `Stacks.SheafOfModules.isFiniteType_of_isFiniteTypeSections`, `Stacks.SheafOfModules.relationsPresheaf`, `Stacks.SheafOfModules.relationsSubmodule`, `Stacks.SheafOfModules.surjective_app_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
