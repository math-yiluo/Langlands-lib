# Sections of an ideal sheaf as the kernel on sections

Module `StacksFrontier.AlgebraicGeometry.ConormalAffineCotangent.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of module sheaves, `exists_section_of_app_eq_zero` lifts a section killed by the map to a section of the kernel; `app_kernel_section_eq_zero` proves the converse. Evaluation preserves kernels and zero morphisms, which gives the section-level result.

For a morphism of schemes `f : A ⟶ B` and an open `O` of `B`, `exists_idealSheaf_section_iff` applies this to the kernel of the structure-sheaf comorphism. A section of `𝒪_B` over `O` is the image of a section of that ideal sheaf exactly when it maps to zero on `f⁻¹(O)`. The criterion can be written as membership in the ring kernel by `exists_idealSheaf_section_iff_mem_ker`. If `f` is quasi-compact and `O` affine, `exists_idealSheaf_section_iff_mem_ker_ideal` identifies the same condition with membership in `f.ker.ideal` at that affine open. The bijection of these sections with the ring kernel, which the module docstring announces, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConormalAffineCotangent/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Conormal.AffineCotangent.Sections.idealSheafSectionsEquivKer`, `Stacks.Conormal.AffineCotangent.Sections.idealSheafSectionsEquivKer_coe`, `Stacks.Conormal.AffineCotangent.Sections.idealSheaf_ι_eq`, `Stacks.Conormal.AffineCotangent.Sections.structureMap_app_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
