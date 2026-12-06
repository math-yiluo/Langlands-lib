# Tensor and scalar-change functors in larger module universes

Module `StacksFrontier.Homology.KFlat.LargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definitions `tensorLeftLarge` and `tensorRightLarge` give the fixed-factor tensor functors on cochain complexes in the indicated enlarged module universe. The definitions `extendScalarsLarge` and `restrictScalarsLarge` apply the module change-of-rings functors degreewise. The theorem `restrictScalarsLarge_acyclic_iff` preserves and reflects acyclicity, since forgetting back to the source ring does not change the underlying terms, differentials or exactness as additive groups. The module docstring also announces that restriction of scalars preserves and reflects quasi-isomorphisms; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/LargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.quasiIso_restrictScalarsLarge_map_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
