# Sectionwise kernels and multiplication by an ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.IdealPowerQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `kernelSubmodule` gives the subsheaf of sections killed by a module map; `kernelSubmoduleIso` identifies it with the categorical kernel via the two maps commuting with the inclusions. For the structure map to the pushforward of a closed subscheme's structure sheaf, `kernelSubmodule_obj_affine` identifies the affine sections with the given ideal, and `idealKernel_isQuasicoherent` proves quasi-coherence for this kernel. The lemma `mem_submodule_of_affine` checks membership by restriction to an affine basis.

For a submodule J of the structure sheaf and a module F, `idealActionPresheaf` is multiplication on pure tensors of sections. Sheafification gives `idealAction` from the sheaf tensor product to F, with the same pure-tensor formula. If these products land in a submodule N on every open, `idealActionLift` gives the factorization through N. This is the kernel and multiplication machinery, not a general ideal-power quotient comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/IdealPowerQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.sectionsModuleRingCatSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
