# Cokernels of epimorphisms

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.KernelGlue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with zero morphisms and a zero object, `isZero_cokernel_of_epi` shows that the cokernel of an epimorphism g is zero, whenever the cokernel exists. Its projection vanishes by cancellation against g; cancelling the cokernel projection then shows that the identity of the cokernel is zero. The statement requires no abelian structure. The two-chart case of the finite-type extension lemma, named in the title of the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/KernelGlue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.eq_zero_of_subsingleton_sections`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.exists_isFiniteType_submodule_isIso_restrict_sup`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.exists_subobject_isFiniteType_isIso_restrict_sup`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isIso_kernel_ι_of_eq_zero`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero_restrict`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
