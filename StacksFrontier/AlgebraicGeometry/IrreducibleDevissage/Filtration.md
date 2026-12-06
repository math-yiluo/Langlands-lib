# Coherence transported across a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.Filtration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules M and N on a scheme X with M ≅ N and N coherent, `isCoherent_of_iso'` gives the coherence of M. It is `isCoherent_of_iso` with the coherence of N taken as an explicit argument rather than an instance.

The isomorphism invariance of the support and of cokernels, and the transport and extension of bounded dévissage filtrations, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Filtration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IrreducibleDevissage.cokernelIsoOfCompIso`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.cokernel_prop_of_eq_comp_iso`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_of_iso`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.hasDevissageWith_snoc`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.stalkIsoOfIso`, `Stacks.AlgebraicGeometry.IrreducibleDevissage.supp_subset_of_iso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
