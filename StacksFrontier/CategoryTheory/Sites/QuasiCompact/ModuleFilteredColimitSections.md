# Restricting local generators of a module presheaf

Module `StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleFilteredColimitSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `generatesLocally_restrict` shows that a finite family of local generators over U of a presheaf of modules over a presheaf of rings remains locally generating after restricting to U′ along an arrow U′→U. Testing over an arrow V→U′ is the same as testing the original family at the composite V→U′→U. The same covering sieve and coefficient sections work by functoriality of restriction. The module docstring also announces results on sections of filtered colimits of sheaves of modules over quasi-compact objects and on covering families of the final object, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleFilteredColimitSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Filtered.exists_hom_of_finite`, `Stacks.Sites.app_apply_congr`, `Stacks.Sites.coversTop_bind`, `Stacks.Sites.coversTop_of_exists_hom`, `Stacks.Sites.epi_stagesDesc`, `Stacks.Sites.exists_covering_stage_of_finite_family`, `Stacks.Sites.exists_covering_stage_of_section`, `Stacks.Sites.exists_stage`, `Stacks.Sites.mem_closure_range_ι`, `Stacks.Sites.stagesDesc`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
