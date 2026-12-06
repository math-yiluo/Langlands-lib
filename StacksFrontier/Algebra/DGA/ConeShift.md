# The underlying map of the identity DG homomorphism

Module `StacksFrontier.Algebra.DGA.ConeShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right differential graded module M over a differential graded algebra, `DifferentialGradedModule.Hom.id_toFun_apply` says that the categorical identity on M sends each element to itself. The equality is definitional and is registered as a simp lemma.

The module docstring describes the comparison of a shifted cone with the cone of a shift and the comparison isomorphisms of the shift; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/ConeShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 1 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
