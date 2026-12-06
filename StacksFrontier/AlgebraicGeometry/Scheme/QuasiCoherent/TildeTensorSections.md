# Linearity of the section map into a tensor product sheaf

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an open of a ringed space, the tensor product of the sections of two module sheaves maps to the sections of their tensor product sheaf via the sheafification unit. The two lemmas of the file, `toTensorSheafSection_add` and `toTensorSheafSection_smul`, show that this map `toTensorSheafSection` respects sums and scalar multiplication over the section ring on that open; both are read off from linearity of the unit's component.

The module docstring announces that on Spec R the global sections of a tensor product of quasi-coherent modules are the tensor product of the global sections; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/TildeTensorSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 2 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
