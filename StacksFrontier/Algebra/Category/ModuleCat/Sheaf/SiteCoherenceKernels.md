# Local generators on a site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteCoherenceKernels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For presheaves of modules over a presheaf of rings on a site, `Stacks.SheafOfModules.isFiniteType_presheaf_of_coversTop` proves finite type from a family of objects covering the terminal sheaf, with a finite generating family on each object. The index type may be in any universe: the proof reindexes by the image set of objects and inherits the covering sieves.

`exists_cover_comb_of_bind` concerns a finite family of sections over U, a morphism V ⟶ U and a section over V. If on each arrow of a covering sieve of V, a further covering sieve expresses the restricted section as a linear combination of the restricted family, the single sieve obtained by composing those covering sieves already works. This uses the transitivity axiom of the topology.

The module docstring also announces finite type of kernels into coherent sheaves (Tag 01BY) and restriction identities. Neither is proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceKernels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.generates_submodule`, `Stacks.SheafOfModules.isFiniteType_kerObj`, `Stacks.SheafOfModules.isFiniteType_kerSubmodule`, `Stacks.SheafOfModules.relations_coe_restrict`, `Stacks.SheafOfModules.relations_coe_sum`, `Stacks.SheafOfModules.restrict_arrow_congr`, `Stacks.SheafOfModules.restrict_sum_smul`, `Stacks.SheafOfModules.submodule_coe_restrict`, `Stacks.SheafOfModules.submodule_coe_sum_smul`, `Stacks.SheafOfModules.sum_smul_mem_submodule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
